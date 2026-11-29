"""Unmodified Python HTTP App: Bidirectional Bank Transfer Deadlock (40P01).
Connects via standard DATABASE_URL. Zero knowledge of everystate.
Mode: TRANSFER_MODE=buggy (locks from_id then to_id -> deadlock) | fixed (canonical lock order).
"""
import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import psycopg2

DATABASE_URL = os.environ["DATABASE_URL"]
MODE = os.environ.get("TRANSFER_MODE", "buggy")
PORT = int(os.environ.get("PORT", "18085"))


class TransferHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length) or b"{}")
        conn = psycopg2.connect(DATABASE_URL)
        conn.autocommit = False
        try:
            with conn.cursor() as cur:
                if self.path == "/transfer":
                    src = int(body["from_id"])
                    dst = int(body["to_id"])
                    amount = int(body["amount"])
                    if MODE == "buggy":
                        cur.execute(
                            "UPDATE accounts SET balance = balance - %s WHERE id = %s",
                            (amount, src),
                        )
                        cur.execute(
                            "UPDATE accounts SET balance = balance + %s WHERE id = %s",
                            (amount, dst),
                        )
                    else:
                        lo, hi = (src, dst) if src < dst else (dst, src)
                        cur.execute("SELECT id FROM accounts WHERE id = %s FOR UPDATE", (lo,))
                        cur.execute("SELECT id FROM accounts WHERE id = %s FOR UPDATE", (hi,))
                        cur.execute(
                            "UPDATE accounts SET balance = balance - %s WHERE id = %s",
                            (amount, src),
                        )
                        cur.execute(
                            "UPDATE accounts SET balance = balance + %s WHERE id = %s",
                            (amount, dst),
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
    ThreadingHTTPServer(("127.0.0.1", PORT), TransferHandler).serve_forever()
