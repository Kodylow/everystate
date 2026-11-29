"""Unmodified Python HTTP App using SQLAlchemy 2.0 ORM + Connection Pool.
Connects via standard DATABASE_URL. Zero knowledge of everystate.
Mode: ORM_MODE=buggy (plain ORM read-modify-write -> double redemption + lost update)
    | fixed (with_for_update() -> safe).
"""
import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from sqlalchemy import Integer, String, create_engine, select
from sqlalchemy.orm import DeclarativeBase, Mapped, Session, mapped_column

DATABASE_URL = os.environ["DATABASE_URL"].replace("postgres://", "postgresql+psycopg2://")
MODE = os.environ.get("ORM_MODE", "buggy")
PORT = int(os.environ.get("PORT", "18088"))


class Base(DeclarativeBase):
    pass


class Coupon(Base):
    __tablename__ = "coupons"
    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    code: Mapped[str] = mapped_column(String, nullable=False)
    uses: Mapped[int] = mapped_column(Integer, nullable=False)
    max_uses: Mapped[int] = mapped_column(Integer, nullable=False)


class Redemption(Base):
    __tablename__ = "redemptions"
    id: Mapped[int] = mapped_column(Integer, primary_key=True)
    coupon_id: Mapped[int] = mapped_column(Integer, nullable=False)


engine = create_engine(DATABASE_URL, pool_size=5, max_overflow=5)


class CouponHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def do_POST(self):
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length) or b"{}")
        try:
            if self.path == "/redeem":
                cid = int(body["coupon_id"])
                uid = int(body["user_id"])
                with Session(engine) as session:
                    stmt = select(Coupon).where(Coupon.id == cid)
                    if MODE == "fixed":
                        stmt = stmt.with_for_update()
                    coupon = session.execute(stmt).scalar_one()
                    if coupon.uses >= coupon.max_uses:
                        session.rollback()
                        self._reply(409, {"error": "coupon_exhausted"})
                        return
                    coupon.uses += 1
                    session.add(Redemption(id=uid, coupon_id=cid))
                    session.commit()
                    self._reply(200, {"ok": True, "uses": coupon.uses})
            else:
                self._reply(404, {"error": "not_found"})
        except Exception as exc:
            self._reply(500, {"error": str(exc)})

    def _reply(self, code, payload):
        data = json.dumps(payload).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


if __name__ == "__main__":
    with engine.connect():
        pass
    engine.dispose()
    ThreadingHTTPServer(("127.0.0.1", PORT), CouponHandler).serve_forever()
