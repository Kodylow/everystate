package main

import (
	"context"
	"encoding/json"
	"net/http"
	"os"

	"github.com/jackc/pgx/v5/pgxpool"
)

type escrowReq struct {
	AccountID int `json:"account_id"`
	Hold      int `json:"hold"`
}

type swapReq struct {
	From int `json:"from"`
	To   int `json:"to"`
	Amt  int `json:"amt"`
}

func main() {
	ctx := context.Background()
	pool, err := pgxpool.New(ctx, os.Getenv("DATABASE_URL"))
	if err != nil {
		panic(err)
	}
	defer pool.Close()

	mux := http.NewServeMux()
	mux.HandleFunc("/health", func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(200)
		w.Write([]byte("ok"))
	})

	// 10. pgx-binary-escrow: COALESCE + SERIAL + RETURNING in Go pgx/v5 binary protocol
	escrowHandler := func(lock bool) http.HandlerFunc {
		return func(w http.ResponseWriter, r *http.Request) {
			var req escrowReq
			_ = json.NewDecoder(r.Body).Decode(&req)
			tx, err := pool.Begin(r.Context())
			if err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			defer tx.Rollback(r.Context())
			var bal int
			q := "SELECT balance FROM escrow_accounts WHERE id = $1"
			if lock {
				q += " FOR UPDATE"
			}
			if err := tx.QueryRow(r.Context(), q, req.AccountID).Scan(&bal); err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			var held int
			if err := tx.QueryRow(r.Context(), "SELECT COALESCE(SUM(amount), 0) FROM escrow_holds WHERE account_id = $1", req.AccountID).Scan(&held); err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			if bal-held < req.Hold {
				w.WriteHeader(200)
				w.Write([]byte(`{"ok":false}`))
				return
			}
			var holdID int
			if err := tx.QueryRow(r.Context(), "INSERT INTO escrow_holds (account_id, amount) VALUES ($1, $2) RETURNING id", req.AccountID, req.Hold).Scan(&holdID); err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			_ = tx.Commit(r.Context())
			w.WriteHeader(200)
			w.Write([]byte(`{"ok":true}`))
		}
	}
	mux.HandleFunc("/buggy/pgx-binary-escrow", escrowHandler(false))
	mux.HandleFunc("/fixed/pgx-binary-escrow", escrowHandler(true))

	// 11. pgx-deadlock-swap: bidirectional transfer deadlock in Go pgx/v5 binary protocol
	swapHandler := func(ordered bool) http.HandlerFunc {
		return func(w http.ResponseWriter, r *http.Request) {
			var req swapReq
			_ = json.NewDecoder(r.Body).Decode(&req)
			tx, err := pool.Begin(r.Context())
			if err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			defer tx.Rollback(r.Context())
			first, second := req.From, req.To
			if ordered && first > second {
				first, second = second, first
			}
			var tmp int
			if err := tx.QueryRow(r.Context(), "SELECT balance FROM vaults WHERE id = $1 FOR UPDATE", first).Scan(&tmp); err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			if err := tx.QueryRow(r.Context(), "SELECT balance FROM vaults WHERE id = $1 FOR UPDATE", second).Scan(&tmp); err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			_, err = tx.Exec(r.Context(), "UPDATE vaults SET balance = balance - $1 WHERE id = $2", req.Amt, req.From)
			if err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			_, err = tx.Exec(r.Context(), "UPDATE vaults SET balance = balance + $1 WHERE id = $2", req.Amt, req.To)
			if err != nil {
				http.Error(w, err.Error(), 500)
				return
			}
			_ = tx.Commit(r.Context())
			w.WriteHeader(200)
			w.Write([]byte(`{"ok":true}`))
		}
	}
	mux.HandleFunc("/buggy/pgx-deadlock-swap", swapHandler(false))
	mux.HandleFunc("/fixed/pgx-deadlock-swap", swapHandler(true))

	port := os.Getenv("PORT")
	if port == "" {
		port = "19110"
	}
	_ = http.ListenAndServe("127.0.0.1:"+port, mux)
}
