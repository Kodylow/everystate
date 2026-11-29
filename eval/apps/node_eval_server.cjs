const http = require("http");
const { Pool } = require("pg");

const port = parseInt(process.env.PORT || "19100", 10);
const pool = new Pool({
  connectionString: process.env.DATABASE_URL,
  max: 10,
});

async function handle(route, body) {
  const client = await pool.connect();
  try {
    switch (route) {
      // 1. drizzle-uuid-invite: gen_random_uuid() PK + single-use invite
      case "/buggy/drizzle-uuid-invite": {
        await client.query("BEGIN");
        const inv = await client.query(
          "SELECT id, used FROM invites WHERE code = $1",
          [body.code]
        );
        if (inv.rows.length === 0 || inv.rows[0].used) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query("UPDATE invites SET used = true WHERE id = $1", [
          inv.rows[0].id,
        ]);
        await client.query(
          "INSERT INTO memberships (id, invite_id, member_name) VALUES (gen_random_uuid()::text, $1, $2) RETURNING id",
          [inv.rows[0].id, body.member]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/drizzle-uuid-invite": {
        await client.query("BEGIN");
        const inv = await client.query(
          "SELECT id, used FROM invites WHERE code = $1 FOR UPDATE",
          [body.code]
        );
        if (inv.rows.length === 0 || inv.rows[0].used) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query("UPDATE invites SET used = true WHERE id = $1", [
          inv.rows[0].id,
        ]);
        await client.query(
          "INSERT INTO memberships (id, invite_id, member_name) VALUES (gen_random_uuid()::text, $1, $2) RETURNING id",
          [inv.rows[0].id, body.member]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 2. coalesce-wallet-topup: COALESCE(SUM(amount), 0) balance check
      case "/buggy/coalesce-wallet-topup": {
        await client.query("BEGIN");
        const res = await client.query(
          "SELECT COALESCE(SUM(amount), 0) AS bal FROM ledger_entries WHERE user_id = $1",
          [body.user_id]
        );
        const bal = parseInt(res.rows[0].bal, 10);
        if (bal < body.debit) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "INSERT INTO ledger_entries (user_id, amount) VALUES ($1, $2)",
          [body.user_id, -body.debit]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/coalesce-wallet-topup": {
        await client.query("BEGIN ISOLATION LEVEL SERIALIZABLE");
        const res = await client.query(
          "SELECT COALESCE(SUM(amount), 0) AS bal FROM ledger_entries WHERE user_id = $1",
          [body.user_id]
        );
        const bal = parseInt(res.rows[0].bal, 10);
        if (bal < body.debit) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "INSERT INTO ledger_entries (user_id, amount) VALUES ($1, $2)",
          [body.user_id, -body.debit]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 3. join-org-seat-check: LEFT JOIN + GROUP BY seat check
      case "/buggy/join-org-seat-check": {
        await client.query("BEGIN");
        const res = await client.query(
          "SELECT o.seat_limit, COUNT(m.id) AS used FROM orgs o LEFT JOIN org_members m ON m.org_id = o.id WHERE o.id = $1 GROUP BY o.id, o.seat_limit",
          [body.org_id]
        );
        const limit = parseInt(res.rows[0].seat_limit, 10);
        const used = parseInt(res.rows[0].used, 10);
        if (used >= limit) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "INSERT INTO org_members (org_id, email) VALUES ($1, $2) RETURNING id",
          [body.org_id, body.email]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/join-org-seat-check": {
        await client.query("BEGIN");
        await client.query("SELECT id FROM orgs WHERE id = $1 FOR UPDATE", [
          body.org_id,
        ]);
        const res = await client.query(
          "SELECT o.seat_limit, COUNT(m.id) AS used FROM orgs o LEFT JOIN org_members m ON m.org_id = o.id WHERE o.id = $1 GROUP BY o.id, o.seat_limit",
          [body.org_id]
        );
        const limit = parseInt(res.rows[0].seat_limit, 10);
        const used = parseInt(res.rows[0].used, 10);
        if (used >= limit) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "INSERT INTO org_members (org_id, email) VALUES ($1, $2) RETURNING id",
          [body.org_id, body.email]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 4. cte-move-credits: WITH CTE atomic debit vs buggy read-then-CTE
      case "/buggy/cte-move-credits": {
        await client.query("BEGIN");
        const w = await client.query(
          "SELECT balance FROM wallets WHERE id = $1",
          [body.wallet_id]
        );
        if (parseInt(w.rows[0].balance, 10) < body.amount) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "WITH moved AS (UPDATE wallets SET balance = balance - $1 WHERE id = $2 RETURNING id) INSERT INTO transfers (wallet_id, amount) SELECT id, $1 FROM moved",
          [body.amount, body.wallet_id]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/cte-move-credits": {
        await client.query("BEGIN");
        await client.query(
          "WITH moved AS (UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1 RETURNING id) INSERT INTO transfers (wallet_id, amount) SELECT id, $1 FROM moved",
          [body.amount, body.wallet_id]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 5. case-when-tier-upgrade: CASE WHEN conditional pricing/credit deduction
      case "/buggy/case-when-tier-upgrade": {
        await client.query("BEGIN");
        const r = await client.query(
          "SELECT CASE WHEN credits >= 50 THEN 1 ELSE 0 END AS eligible, credits FROM billing_accounts WHERE id = $1",
          [body.account_id]
        );
        if (parseInt(r.rows[0].eligible, 10) === 0) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        const nextCredits = parseInt(r.rows[0].credits, 10) - 50;
        await client.query(
          "UPDATE billing_accounts SET credits = $1, tier = CASE WHEN $1 >= 0 THEN 'pro' ELSE 'free' END WHERE id = $2",
          [nextCredits, body.account_id]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/case-when-tier-upgrade": {
        await client.query("BEGIN");
        const r = await client.query(
          "SELECT CASE WHEN credits >= 50 THEN 1 ELSE 0 END AS eligible, credits FROM billing_accounts WHERE id = $1 FOR UPDATE",
          [body.account_id]
        );
        if (parseInt(r.rows[0].eligible, 10) === 0) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        const nextCredits = parseInt(r.rows[0].credits, 10) - 50;
        await client.query(
          "UPDATE billing_accounts SET credits = $1, tier = CASE WHEN $1 >= 0 THEN 'pro' ELSE 'free' END WHERE id = $2",
          [nextCredits, body.account_id]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 6. session-upsert-race: Replit connect-pg-simple style session counter upsert
      case "/buggy/session-upsert-race": {
        await client.query("BEGIN");
        const cur = await client.query(
          "SELECT visits FROM user_sessions WHERE sid = $1",
          [body.sid]
        );
        const nextVisits =
          (cur.rows.length > 0 ? parseInt(cur.rows[0].visits, 10) : 0) + 1;
        await client.query(
          "INSERT INTO user_sessions (sid, visits, updated_at) VALUES ($1, $2, NOW()) ON CONFLICT (sid) DO UPDATE SET visits = EXCLUDED.visits, updated_at = EXCLUDED.updated_at",
          [body.sid, nextVisits]
        );
        await client.query("COMMIT");
        return { ok: true, visits: nextVisits };
      }
      case "/fixed/session-upsert-race": {
        await client.query("BEGIN");
        const cur = await client.query(
          "SELECT visits FROM user_sessions WHERE sid = $1 FOR UPDATE",
          [body.sid]
        );
        const nextVisits =
          (cur.rows.length > 0 ? parseInt(cur.rows[0].visits, 10) : 0) + 1;
        await client.query(
          "INSERT INTO user_sessions (sid, visits, updated_at) VALUES ($1, $2, NOW()) ON CONFLICT (sid) DO UPDATE SET visits = EXCLUDED.visits, updated_at = EXCLUDED.updated_at",
          [body.sid, nextVisits]
        );
        await client.query("COMMIT");
        return { ok: true, visits: nextVisits };
      }

      // 7. multirow-order-items: multi-row INSERT VALUES (...), (...)
      case "/buggy/multirow-order-items": {
        await client.query("BEGIN");
        const p = await client.query(
          "SELECT stock FROM products WHERE id = $1",
          [body.product_id]
        );
        if (parseInt(p.rows[0].stock, 10) < 2) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "UPDATE products SET stock = stock - 2 WHERE id = $1",
          [body.product_id]
        );
        await client.query(
          "INSERT INTO order_lines (product_id, buyer, qty) VALUES ($1, $2, 1), ($1, $2, 1)",
          [body.product_id, body.buyer]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/multirow-order-items": {
        await client.query("BEGIN");
        const p = await client.query(
          "SELECT stock FROM products WHERE id = $1 FOR UPDATE",
          [body.product_id]
        );
        if (parseInt(p.rows[0].stock, 10) < 2) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "UPDATE products SET stock = stock - 2 WHERE id = $1",
          [body.product_id]
        );
        await client.query(
          "INSERT INTO order_lines (product_id, buyer, qty) VALUES ($1, $2, 1), ($1, $2, 1)",
          [body.product_id, body.buyer]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 8. subquery-coupon-limit: scalar subquery in SELECT projection
      case "/buggy/subquery-coupon-limit": {
        await client.query("BEGIN");
        const r = await client.query(
          "SELECT max_uses, (SELECT COUNT(*) FROM coupon_uses WHERE code = $1) AS used FROM promo_codes WHERE code = $1",
          [body.code]
        );
        if (parseInt(r.rows[0].used, 10) >= parseInt(r.rows[0].max_uses, 10)) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "INSERT INTO coupon_uses (code, user_name) VALUES ($1, $2)",
          [body.code, body.user]
        );
        await client.query("COMMIT");
        return { ok: true };
      }
      case "/fixed/subquery-coupon-limit": {
        await client.query("BEGIN");
        const r = await client.query(
          "SELECT max_uses, (SELECT COUNT(*) FROM coupon_uses WHERE code = $1) AS used FROM promo_codes WHERE code = $1 FOR UPDATE",
          [body.code]
        );
        if (parseInt(r.rows[0].used, 10) >= parseInt(r.rows[0].max_uses, 10)) {
          await client.query("ROLLBACK");
          return { ok: false };
        }
        await client.query(
          "INSERT INTO coupon_uses (code, user_name) VALUES ($1, $2)",
          [body.code, body.user]
        );
        await client.query("COMMIT");
        return { ok: true };
      }

      // 9. update-from-batch-claim: UPDATE ... FROM (SELECT ... LIMIT 1)
      case "/buggy/update-from-batch-claim": {
        await client.query("BEGIN");
        const r = await client.query(
          "UPDATE batch_tasks SET status = 'running', worker = $1 FROM (SELECT id FROM batch_tasks WHERE status = 'queued' ORDER BY id LIMIT 1) sub WHERE batch_tasks.id = sub.id RETURNING batch_tasks.id",
          [body.worker]
        );
        await client.query("COMMIT");
        return { ok: r.rows.length > 0, claimed: r.rows[0]?.id ?? null };
      }
      case "/fixed/update-from-batch-claim": {
        await client.query("BEGIN");
        const r = await client.query(
          "UPDATE batch_tasks SET status = 'running', worker = $1 FROM (SELECT id FROM batch_tasks WHERE status = 'queued' ORDER BY id LIMIT 1 FOR UPDATE SKIP LOCKED) sub WHERE batch_tasks.id = sub.id RETURNING batch_tasks.id",
          [body.worker]
        );
        await client.query("COMMIT");
        return { ok: r.rows.length > 0, claimed: r.rows[0]?.id ?? null };
      }

      default:
        return { error: "unknown route" };
    }
  } catch (e) {
    try {
      await client.query("ROLLBACK");
    } catch (_) {}
    return { error: e.message, code: e.code };
  } finally {
    client.release();
  }
}

const server = http.createServer((req, res) => {
  if (req.url === "/health") {
    res.writeHead(200);
    res.end("ok");
    return;
  }
  let raw = "";
  req.on("data", (chunk) => (raw += chunk));
  req.on("end", async () => {
    const body = raw ? JSON.parse(raw) : {};
    const out = await handle(req.url, body);
    res.writeHead(200, { "Content-Type": "application/json" });
    res.end(JSON.stringify(out));
  });
});

server.listen(port, "127.0.0.1", () => {});
