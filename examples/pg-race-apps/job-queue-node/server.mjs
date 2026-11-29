// Unmodified Node.js HTTP Job Queue Worker using pg.Pool + ORDER BY LIMIT 1 + RETURNING.
// Mode: QUEUE_MODE=buggy (plain SELECT) | fixed (FOR UPDATE SKIP LOCKED).
import http from 'node:http';
import pg from 'pg';

const pool = new pg.Pool({ connectionString: process.env.DATABASE_URL, max: 10 });
const MODE = process.env.QUEUE_MODE ?? 'buggy';
const PORT = Number(process.env.PORT ?? 18086);

const server = http.createServer(async (req, res) => {
  if (req.method === 'POST' && req.url === '/claim') {
    const client = await pool.connect();
    try {
      await client.query('BEGIN');
      const selSql = MODE === 'buggy'
        ? "SELECT id FROM jobs WHERE status = 'queued' ORDER BY id LIMIT 1"
        : "SELECT id FROM jobs WHERE status = 'queued' ORDER BY id LIMIT 1 FOR UPDATE SKIP LOCKED";
      const r = await client.query(selSql);
      if (r.rows.length === 0) {
        await client.query('ROLLBACK');
        return reply(res, 204, {});
      }
      const jobId = r.rows[0].id;
      const upd = await client.query(
        "UPDATE jobs SET status = 'claimed', claims = claims + 1 WHERE id = $1 RETURNING id",
        [jobId]
      );
      await client.query('COMMIT');
      return reply(res, 200, { claimed: upd.rows[0].id });
    } catch (e) {
      try { await client.query('ROLLBACK'); } catch {}
      return reply(res, 500, { error: String(e) });
    } finally {
      client.release();
    }
  }
  reply(res, 404, { error: 'not_found' });
});

function reply(res, code, obj) {
  const s = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(s) });
  res.end(s);
}

server.listen(PORT, '127.0.0.1');
