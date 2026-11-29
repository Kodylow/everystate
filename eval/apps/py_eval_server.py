import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from sqlalchemy import Column, Integer, String, create_engine, select
from sqlalchemy.orm import DeclarativeBase, Session


class Base(DeclarativeBase):
    pass


class CreditWallet(Base):
    __tablename__ = "credit_wallets"
    id = Column(Integer, primary_key=True)
    balance = Column(Integer, nullable=False)


dsn = os.environ["DATABASE_URL"].replace("postgresql://", "postgresql+psycopg2://", 1)
engine = create_engine(dsn, pool_size=6, max_overflow=4)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        pass

    def do_GET(self):
        if self.path == "/health":
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b"ok")

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length) or b"{}")
        lock = self.path.startswith("/fixed/")
        with Session(engine) as session:
            with session.begin():
                with session.begin_nested():
                    stmt = select(CreditWallet).where(CreditWallet.id == body["wallet_id"])
                    if lock:
                        stmt = stmt.with_for_update()
                    w = session.execute(stmt).scalar_one()
                    if w.balance >= body["debit"]:
                        w.balance = w.balance - body["debit"]
                        ok = True
                    else:
                        ok = False
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write(json.dumps({"ok": ok}).encode())


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "19120"))
    ThreadingHTTPServer(("127.0.0.1", port), Handler).serve_forever()
