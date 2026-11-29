#!/usr/bin/env python3
import json
import os
import random

os.makedirs("eval/specs", exist_ok=True)

NODE_CMD = [
    "env",
    "NODE_PATH=/tmp/eval-node-deps/node_modules",
    "node",
    "eval/apps/node_eval_server.cjs",
]
GO_CMD = ["/tmp/eval-go-server"]
PY_CMD = ["python3", "eval/apps/py_eval_server.py"]

PAIRS = [
    {
        "id": "drizzle-uuid-invite",
        "cmd": NODE_CMD,
        "port": 19101,
        "setup_sql": (
            "DROP TABLE IF EXISTS memberships, invites;"
            "CREATE TABLE invites (id INT PRIMARY KEY, code TEXT NOT NULL, used BOOLEAN NOT NULL);"
            "CREATE TABLE memberships (id TEXT PRIMARY KEY, invite_id INT NOT NULL, member_name TEXT NOT NULL);"
            "INSERT INTO invites VALUES (1, 'TEAM-42', false);"
        ),
        "tables": ["invites", "memberships"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/drizzle-uuid-invite", "body": json.dumps({"code": "TEAM-42", "member": "alice"})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/drizzle-uuid-invite", "body": json.dumps({"code": "TEAM-42", "member": "bob"})},
        ],
    },
    {
        "id": "coalesce-wallet-topup",
        "cmd": NODE_CMD,
        "port": 19102,
        "setup_sql": (
            "DROP TABLE IF EXISTS ledger_entries;"
            "CREATE TABLE ledger_entries (id SERIAL PRIMARY KEY, user_id INT NOT NULL, amount INT NOT NULL);"
            "INSERT INTO ledger_entries (user_id, amount) VALUES (1, 100);"
        ),
        "tables": ["ledger_entries"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/coalesce-wallet-topup", "body": json.dumps({"user_id": 1, "debit": 80})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/coalesce-wallet-topup", "body": json.dumps({"user_id": 1, "debit": 80})},
        ],
    },
    {
        "id": "join-org-seat-check",
        "cmd": NODE_CMD,
        "port": 19103,
        "setup_sql": (
            "DROP TABLE IF EXISTS org_members, orgs;"
            "CREATE TABLE orgs (id INT PRIMARY KEY, seat_limit INT NOT NULL);"
            "CREATE TABLE org_members (id SERIAL PRIMARY KEY, org_id INT NOT NULL, email TEXT NOT NULL);"
            "INSERT INTO orgs VALUES (1, 1);"
        ),
        "tables": ["orgs", "org_members"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/join-org-seat-check", "body": json.dumps({"org_id": 1, "email": "a@replit.com"})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/join-org-seat-check", "body": json.dumps({"org_id": 1, "email": "b@replit.com"})},
        ],
    },
    {
        "id": "cte-move-credits",
        "cmd": NODE_CMD,
        "port": 19104,
        "setup_sql": (
            "DROP TABLE IF EXISTS transfers, wallets;"
            "CREATE TABLE wallets (id INT PRIMARY KEY, balance INT NOT NULL);"
            "CREATE TABLE transfers (id SERIAL PRIMARY KEY, wallet_id INT NOT NULL, amount INT NOT NULL);"
            "INSERT INTO wallets VALUES (1, 100);"
        ),
        "tables": ["wallets", "transfers"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/cte-move-credits", "body": json.dumps({"wallet_id": 1, "amount": 80})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/cte-move-credits", "body": json.dumps({"wallet_id": 1, "amount": 80})},
        ],
    },
    {
        "id": "case-when-tier-upgrade",
        "cmd": NODE_CMD,
        "port": 19105,
        "setup_sql": (
            "DROP TABLE IF EXISTS billing_accounts;"
            "CREATE TABLE billing_accounts (id INT PRIMARY KEY, credits INT NOT NULL, tier TEXT NOT NULL);"
            "INSERT INTO billing_accounts VALUES (1, 80, 'free');"
        ),
        "tables": ["billing_accounts"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/case-when-tier-upgrade", "body": json.dumps({"account_id": 1})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/case-when-tier-upgrade", "body": json.dumps({"account_id": 1})},
        ],
    },
    {
        "id": "session-upsert-race",
        "cmd": NODE_CMD,
        "port": 19106,
        "setup_sql": (
            "DROP TABLE IF EXISTS user_sessions;"
            "CREATE TABLE user_sessions (sid TEXT PRIMARY KEY, visits INT NOT NULL, updated_at TIMESTAMP NOT NULL DEFAULT NOW());"
            "INSERT INTO user_sessions (sid, visits) VALUES ('sess-1', 1);"
        ),
        "tables": ["user_sessions"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/session-upsert-race", "body": json.dumps({"sid": "sess-1"})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/session-upsert-race", "body": json.dumps({"sid": "sess-1"})},
        ],
    },
    {
        "id": "multirow-order-items",
        "cmd": NODE_CMD,
        "port": 19107,
        "setup_sql": (
            "DROP TABLE IF EXISTS order_lines, products;"
            "CREATE TABLE products (id INT PRIMARY KEY, stock INT NOT NULL);"
            "CREATE TABLE order_lines (id SERIAL PRIMARY KEY, product_id INT NOT NULL, buyer TEXT NOT NULL, qty INT NOT NULL);"
            "INSERT INTO products VALUES (1, 2);"
        ),
        "tables": ["products", "order_lines"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/multirow-order-items", "body": json.dumps({"product_id": 1, "buyer": "alice"})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/multirow-order-items", "body": json.dumps({"product_id": 1, "buyer": "bob"})},
        ],
    },
    {
        "id": "subquery-coupon-limit",
        "cmd": NODE_CMD,
        "port": 19108,
        "setup_sql": (
            "DROP TABLE IF EXISTS coupon_uses, promo_codes;"
            "CREATE TABLE promo_codes (code TEXT PRIMARY KEY, max_uses INT NOT NULL);"
            "CREATE TABLE coupon_uses (id SERIAL PRIMARY KEY, code TEXT NOT NULL, user_name TEXT NOT NULL);"
            "INSERT INTO promo_codes VALUES ('SAVE50', 1);"
        ),
        "tables": ["promo_codes", "coupon_uses"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/subquery-coupon-limit", "body": json.dumps({"code": "SAVE50", "user": "alice"})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/subquery-coupon-limit", "body": json.dumps({"code": "SAVE50", "user": "bob"})},
        ],
    },
    {
        "id": "update-from-batch-claim",
        "cmd": NODE_CMD,
        "port": 19109,
        "setup_sql": (
            "DROP TABLE IF EXISTS batch_tasks;"
            "CREATE TABLE batch_tasks (id INT PRIMARY KEY, status TEXT NOT NULL, worker TEXT);"
            "INSERT INTO batch_tasks VALUES (1, 'queued', NULL), (2, 'queued', NULL);"
        ),
        "tables": ["batch_tasks"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/update-from-batch-claim", "body": json.dumps({"worker": "w1"})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/update-from-batch-claim", "body": json.dumps({"worker": "w2"})},
        ],
    },
    {
        "id": "pgx-binary-escrow",
        "cmd": GO_CMD,
        "port": 19111,
        "setup_sql": (
            "DROP TABLE IF EXISTS escrow_holds, escrow_accounts;"
            "CREATE TABLE escrow_accounts (id INT PRIMARY KEY, balance INT NOT NULL);"
            "CREATE TABLE escrow_holds (id SERIAL PRIMARY KEY, account_id INT NOT NULL, amount INT NOT NULL);"
            "INSERT INTO escrow_accounts VALUES (1, 100);"
        ),
        "tables": ["escrow_accounts", "escrow_holds"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/pgx-binary-escrow", "body": json.dumps({"account_id": 1, "hold": 80})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/pgx-binary-escrow", "body": json.dumps({"account_id": 1, "hold": 80})},
        ],
    },
    {
        "id": "pgx-deadlock-swap",
        "cmd": GO_CMD,
        "port": 19112,
        "setup_sql": (
            "DROP TABLE IF EXISTS vaults;"
            "CREATE TABLE vaults (id INT PRIMARY KEY, balance INT NOT NULL);"
            "INSERT INTO vaults VALUES (1, 100), (2, 100);"
        ),
        "tables": ["vaults"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/pgx-deadlock-swap", "body": json.dumps({"from": 1, "to": 2, "amt": 20})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/pgx-deadlock-swap", "body": json.dumps({"from": 2, "to": 1, "amt": 30})},
        ],
    },
    {
        "id": "sqlalchemy-savepoint-retry",
        "cmd": PY_CMD,
        "port": 19121,
        "setup_sql": (
            "DROP TABLE IF EXISTS credit_wallets;"
            "CREATE TABLE credit_wallets (id INT PRIMARY KEY, balance INT NOT NULL);"
            "INSERT INTO credit_wallets VALUES (1, 100);"
        ),
        "tables": ["credit_wallets"],
        "requests": [
            {"actor": "conn1", "method": "POST", "path": "/{mode}/sqlalchemy-savepoint-retry", "body": json.dumps({"wallet_id": 1, "debit": 80})},
            {"actor": "conn2", "method": "POST", "path": "/{mode}/sqlalchemy-savepoint-retry", "body": json.dumps({"wallet_id": 1, "debit": 80})},
        ],
    },
]

# Deterministic random 50/50 train/test split
rng = random.Random(42)
ids = [p["id"] for p in PAIRS]
rng.shuffle(ids)
split = {
    "seed": 42,
    "train": sorted(ids[: len(ids) // 2]),
    "test": sorted(ids[len(ids) // 2 :]),
}
with open("eval/split.json", "w") as f:
    json.dump(split, f, indent=2)

for p in PAIRS:
    for mode in ("buggy", "fixed"):
        reqs = []
        for r in p["requests"]:
            reqs.append({
                "actor": r["actor"],
                "method": r["method"],
                "path": r["path"].replace("{mode}", mode),
                "body": r["body"],
            })
        spec = {
            "name": f"{p['id']}-{mode}",
            "app_cmd": p["cmd"],
            "app_port": p["port"] + (0 if mode == "buggy" else 100),
            "health_path": "/health",
            "setup_sql": p["setup_sql"],
            "tables": p["tables"],
            "invariants": [],
            "requests": reqs,
        }
        with open(f"eval/specs/{p['id']}-{mode}.json", "w") as f:
            json.dump(spec, f, indent=2)

print(f"Generated {len(PAIRS) * 2} specs. Train={split['train']} | Test={len(split['test'])} pairs (held out).")
