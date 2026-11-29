"""Unmodified Python HTTP App: Kleppmann DDIA Multi-Account Write Skew (SUM(balance) >= 100).
Connects via standard DATABASE_URL. Zero knowledge of everystate.
Mode: DDIA_MODE=buggy (REPEATABLE READ) | fixed (SERIALIZABLE).
"""
import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import psycopg2

DATABASE_URL = os.environ["DATABASE_URL"]
MODE = os.environ.get("DDIA_MODE", "buggy")
PORT = int(os.environ.get("PORT", "18084"))


class DdiaHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length) or b"{}")
        conn = psycopg2.connect(DATABASE_URL)
        conn.autocommit = False
        try:
            with conn.cursor() as cur:
                if self.path == "/withdraw":
                    acct_id = int(body["account_id"])
                    amount = int(body["amount"])
                    iso = "REPEATABLE READ" if MODE == "buggy" else "SERIALIZABLE"
                    cur.execute(f"BEGIN ISOLATION LEVEL {iso}")
                    cur.execute("SELECT SUM(balance) FROM accounts WHERE owner_id = 1")
                    total = cur.fetchone()[0]
                    if total - amount < 100:
                        cur.execute("ROLLBACK")
                        self._reply(400, {"error": "below_combined_minimum"})
                        return
                    cur.execute(
                        "UPDATE accounts SET balance = balance - %s WHERE id = %s",
                        (amount, acct_id),
                    )
                    cur.execute("COMMIT")
                    self._reply(200, {"ok": True})
                else:
                    self._reply(404, {"error": "not_found"})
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
    ThreadingHTTPServer(("127.0.0.1", PORT), DdiaHandler).serve_forever()
