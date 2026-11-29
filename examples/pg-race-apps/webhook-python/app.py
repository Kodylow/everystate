"""Unmodified Python HTTP Payment Webhook Worker (psycopg2).
Connects to PostgreSQL via standard DATABASE_URL. Zero knowledge of everystate.
Mode controlled by WEBHOOK_MODE=buggy|fixed.
"""
import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import psycopg2

DATABASE_URL = os.environ["DATABASE_URL"]
MODE = os.environ.get("WEBHOOK_MODE", "buggy")
PORT = int(os.environ.get("PORT", "18083"))


class WebhookHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length) or b"{}")
        conn = psycopg2.connect(DATABASE_URL)
        conn.autocommit = False
        try:
            with conn.cursor() as cur:
                if self.path == "/webhook":
                    order_id = int(body["order_id"])
                    event_id = str(body["event_id"])
                    if MODE == "buggy":
                        # Buggy: checks order status in Python, increments sent_receipts before
                        # claiming the webhook event, then commits — duplicate delivery double-sends!
                        cur.execute("SELECT status FROM orders WHERE id = %s", (order_id,))
                        status = cur.fetchone()[0]
                        if status != "pending":
                            conn.rollback()
                            self._reply(200, {"duplicate": True})
                            return
                        cur.execute("UPDATE orders SET status = 'paid', receipts = receipts + 1 WHERE id = %s", (order_id,))
                        cur.execute(
                            "INSERT INTO processed_events (event_id) VALUES (%s) ON CONFLICT DO NOTHING",
                            (event_id,),
                        )
                        conn.commit()
                        self._reply(200, {"ok": True})
                    else:
                        # Fixed: claim event_id in processed_events first inside transaction
                        cur.execute(
                            "INSERT INTO processed_events (event_id) VALUES (%s) ON CONFLICT DO NOTHING",
                            (event_id,),
                        )
                        if cur.rowcount == 0:
                            conn.rollback()
                            self._reply(200, {"duplicate": True})
                            return
                        cur.execute(
                            "UPDATE orders SET status = 'paid', receipts = receipts + 1 WHERE id = %s AND status = 'pending'",
                            (order_id,),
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
    ThreadingHTTPServer(("127.0.0.1", PORT), WebhookHandler).serve_forever()
