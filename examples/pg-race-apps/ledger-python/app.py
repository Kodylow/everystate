"""Unmodified Python HTTP Wallet/Ledger Service (psycopg2).
Connects to PostgreSQL via standard DATABASE_URL. Zero knowledge of everystate.
Mode controlled by LEDGER_MODE=buggy|fixed.
"""
import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import psycopg2

DATABASE_URL = os.environ["DATABASE_URL"]
MODE = os.environ.get("LEDGER_MODE", "buggy")
PORT = int(os.environ.get("PORT", "18081"))


class LedgerHandler(BaseHTTPRequestHandler):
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
                    if MODE == "buggy":
                        # Buggy: plain SELECT check then UPDATE under READ COMMITTED
                        cur.execute("SELECT balance FROM accounts WHERE id = %s", (acct_id,))
                        bal = cur.fetchone()[0]
                        if bal < amount:
                            conn.rollback()
                            self._reply(400, {"error": "insufficient_funds"})
                            return
                        cur.execute(
                            "UPDATE accounts SET balance = balance - %s WHERE id = %s",
                            (amount, acct_id),
                        )
                        conn.commit()
                        self._reply(200, {"ok": True})
                    else:
                        # Fixed: lock row FOR UPDATE inside transaction
                        cur.execute(
                            "SELECT balance FROM accounts WHERE id = %s FOR UPDATE",
                            (acct_id,),
                        )
                        bal = cur.fetchone()[0]
                        if bal < amount:
                            conn.rollback()
                            self._reply(400, {"error": "insufficient_funds"})
                            return
                        cur.execute(
                            "UPDATE accounts SET balance = balance - %s WHERE id = %s",
                            (amount, acct_id),
                        )
                        conn.commit()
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
    ThreadingHTTPServer(("127.0.0.1", PORT), LedgerHandler).serve_forever()
