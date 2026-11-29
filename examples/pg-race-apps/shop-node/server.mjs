// Unmodified Node.js HTTP E-Commerce Checkout & Inventory Service (node-postgres Extended Query).
// Connects to PostgreSQL via standard DATABASE_URL. Zero knowledge of everystate.
// Mode controlled by SHOP_MODE=buggy|fixed.
import http from 'node:http';
import pg from 'pg';

const DATABASE_URL = process.env.DATABASE_URL;
const MODE = process.env.SHOP_MODE ?? 'buggy';
const PORT = Number(process.env.PORT ?? 18082);

const server = http.createServer(async (req, res) => {
  let raw = '';
  for await (const chunk of req) raw += chunk;
  const body = raw ? JSON.parse(raw) : {};
  const client = new pg.Client({ connectionString: DATABASE_URL });
  await client.connect();
  try {
    if (req.method === 'POST' && req.url === '/checkout') {
      const skuId = Number(body.sku_id ?? 1);
      const qty = Number(body.qty ?? 1);
      if (MODE === 'buggy') {
        // Buggy: read stock, check in JS, then decrement without a guard or row lock
        await client.query('BEGIN');
        const r = await client.query('SELECT stock FROM inventory WHERE id = $1', [skuId]);
        if (r.rows[0].stock < qty) {
          await client.query('ROLLBACK');
          return reply(res, 409, { error: 'out_of_stock' });
        }
        await client.query('UPDATE inventory SET stock = stock - $1 WHERE id = $2', [qty, skuId]);
        await client.query('COMMIT');
        return reply(res, 200, { ok: true });
      } else {
        // Fixed: guarded atomic decrement in Postgres
        await client.query('BEGIN');
        const r = await client.query(
          'UPDATE inventory SET stock = stock - $1 WHERE id = $2 AND stock >= $3',
          [qty, skuId, qty]
        );
        if (r.rowCount === 0) {
          await client.query('ROLLBACK');
          return reply(res, 409, { error: 'out_of_stock' });
        }
        await client.query('COMMIT');
        return reply(res, 200, { ok: true });
      }
    }
    reply(res, 404, { error: 'not_found' });
  } catch (e) {
    try { await client.query('ROLLBACK'); } catch {}
    reply(res, 500, { error: String(e) });
  } finally {
    await client.end();
  }
});

function reply(res, code, obj) {
  const s = JSON.stringify(obj);
  res.writeHead(code, { 'Content-Type': 'application/json', 'Content-Length': Buffer.byteLength(s) });
  res.end(s);
}

server.listen(PORT, '127.0.0.1');
