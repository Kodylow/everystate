"""Unmodified Python HTTP App: Crash-Before-Commit Split-Brain + Retry.
Mode: CRASH_MODE=buggy (external gateway charge recorded in autocommit BEFORE tx commits order ->
crash before COMMIT + retry double-charges!) | fixed (atomic single transaction).
"""
import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import psycopg2

DATABASE_URL = os.environ["DATABASE_URL"]
MODE = os.environ.get("CRASH_MODE", "buggy")
PORT = int(os.environ.get("PORT", "18087"))


class CrashRetryHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length) or b"{}")
        conn = psycopg2.connect(DATABASE_URL)
        try:
            order_id = int(body["order_id"])
            attempt = int(body["attempt"])
            if MODE == "buggy":
                # Buggy: checks status, records external charge in autocommit, THEN starts tx to mark order paid.
                # If the worker crashes before COMMIT, the external charge already happened and retry double-charges!
                conn.autocommit = True
                with conn.cursor() as cur:
                    cur.execute("SELECT status FROM orders WHERE id = %s", (order_id,))
                    if cur.fetchone()[0] != "pending":
                        self._reply(200, {"already_paid": True})
                        return
                    cur.execute(
                        "INSERT INTO charges (id, order_id) VALUES (%s, %s)",
                        (attempt, order_id),
                    )
                conn.autocommit = False
                with conn.cursor() as cur:
                    cur.execute("UPDATE orders SET status = 'paid' WHERE id = %s", (order_id,))
                    conn.commit()
                self._reply(200, {"ok": True})
            else:
                # Fixed: single atomic transaction with row lock — crash before COMMIT rolls back BOTH!
                conn.autocommit = False
                with conn.cursor() as cur:
                    cur.execute(
                        "SELECT status FROM orders WHERE id = %s FOR UPDATE",
                        (order_id,),
                    )
                    if cur.fetchone()[0] != "pending":
                        conn.rollback()
                        self._reply(200, {"already_paid": True})
                        return
                    cur.execute("UPDATE orders SET status = 'paid' WHERE id = %s", (order_id,))
                    cur.execute(
                        "INSERT INTO charges (id, order_id) VALUES (%s, %s)",
                        (attempt, order_id),
                    )
                    conn.commit()
                self._reply(200, {"ok": True})
        except Exception as exc:
            try:
                conn.rollback()
            except Exception:
                pass
            self._reply(500, {"error": str(exc)})
        finally:
            conn.close()

    def _reply(self, code, payload):
        data = json.dumps(payload).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


if __name__ == "__main__":
    ThreadingHTTPServer(("127.0.0.1", PORT), CrashRetryHandler).serve_forever()
