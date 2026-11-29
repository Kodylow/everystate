// Unmodified Go HTTP service using jackc/pgx/v5/pgxpool (binary wire protocol + statement cache).
// Zero knowledge of everystate. Reads DATABASE_URL automatically.
// Mode: PGX_MODE=buggy (plain SELECT) | fixed (SELECT ... FOR UPDATE).
package main

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"os"

	"github.com/jackc/pgx/v5/pgxpool"
)

type reserveReq struct {
	OrgID int `json:"org_id"`
}

func main() {
	ctx := context.Background()
	mode := os.Getenv("PGX_MODE")
	if mode == "" {
		mode = "buggy"
	}
	port := os.Getenv("PORT")
	if port == "" {
		port = "18090"
	}

	pool, err := pgxpool.New(ctx, os.Getenv("DATABASE_URL"))
	if err != nil {
		fmt.Fprintf(os.Stderr, "pgxpool.New: %v\n", err)
		os.Exit(1)
	}
	defer pool.Close()

	mux := http.NewServeMux()
	mux.HandleFunc("/reserve", func(w http.ResponseWriter, r *http.Request) {
		var req reserveReq
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		tx, err := pool.Begin(r.Context())
		if err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		defer tx.Rollback(r.Context())

		selSQL := "SELECT active, max_active FROM quotas WHERE id = $1"
		if mode == "fixed" {
			selSQL = "SELECT active, max_active FROM quotas WHERE id = $1 FOR UPDATE"
		}
		var active, maxActive int
		if err := tx.QueryRow(r.Context(), selSQL, req.OrgID).Scan(&active, &maxActive); err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		if active >= maxActive {
			w.WriteHeader(http.StatusConflict)
			_, _ = w.Write([]byte(`{"error":"quota_exceeded"}`))
			return
		}
		if _, err := tx.Exec(r.Context(), "UPDATE quotas SET active = active + 1 WHERE id = $1", req.OrgID); err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		var allocID int
		if err := tx.QueryRow(r.Context(), "INSERT INTO allocations (org_id, status) VALUES ($1, $2) RETURNING id", req.OrgID, "reserved").Scan(&allocID); err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		if err := tx.Commit(r.Context()); err != nil {
			http.Error(w, err.Error(), http.StatusInternalServerError)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		_, _ = fmt.Fprintf(w, `{"ok":true,"allocation_id":%d}`, allocID)
	})

	_ = http.ListenAndServe("127.0.0.1:"+port, mux)
}
