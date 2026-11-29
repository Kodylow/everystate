// Race corpus. Each fixture is real application code (async functions that talk to Postgres through
// db.query and announce outside-world side effects through effect()), the promises it must keep, and
// the label: is there a real Postgres schedule that breaks a promise? Labels come from the bug's
// construction and are checked independently by stress testing and by targeted replay (eval.mjs).
const ORDER_EDGES = [
  ['pending', 'paid'], ['pending', 'cancelled'], ['paid', 'shipped'], ['paid', 'refunded'],
];

const orders = {
  table: 'orders',
  col: 'status',
  edges: ORDER_EDGES,
  async setup(db) {
    await db.query(`DROP TABLE IF EXISTS orders, processed_events, shipments CASCADE`);
    await db.query(`CREATE TABLE orders (id int primary key, status text not null, note text)`);
    await db.query(`CREATE TABLE processed_events (event_id text primary key)`);
    await db.query(`CREATE TABLE shipments (order_id int primary key, carrier text)`);
  },
  async seed(db, status) {
    await db.query(`INSERT INTO orders (id, status) VALUES (1, $1)`, [status]);
  },
};

const fx = (o) => ({ ...orders, ...o });

export const fixtures = [
  fx({
    name: 'cancel-vs-pay-rmw',
    bug: true,
    why: 'cancel reads pending, payment webhook commits paid, cancel overwrites with cancelled',
    initial: 'pending',
    procs: [{ id: 'cancel', writer: 'cancel' }, { id: 'pay', writer: 'pay' }],
    once: [],
    writers: {
      async cancel({ db }) {
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'pending') return;
        await db.query(`UPDATE orders SET status = 'cancelled' WHERE id = $1`, [1]);
      },
      async pay({ db }) {
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
      },
    },
  }),
  fx({
    name: 'cancel-vs-pay-cas',
    bug: false,
    why: 'both transitions are guarded single statements',
    initial: 'pending',
    procs: [{ id: 'cancel', writer: 'cancel' }, { id: 'pay', writer: 'pay' }],
    once: [],
    writers: {
      async cancel({ db }) {
        await db.query(`UPDATE orders SET status = 'cancelled' WHERE id = $1 AND status = 'pending'`, [1]);
      },
      async pay({ db }) {
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
      },
    },
  }),
  fx({
    name: 'cancel-for-update-in-tx',
    bug: false,
    why: 'SELECT FOR UPDATE inside a transaction holds the row lock until commit',
    initial: 'pending',
    procs: [{ id: 'cancel', writer: 'cancel' }, { id: 'pay', writer: 'pay' }],
    once: [],
    writers: {
      async cancel({ db }) {
        await db.query(`BEGIN`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1 FOR UPDATE`, [1]);
        if (r.rows[0].status !== 'pending') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'cancelled' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
      async pay({ db }) {
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
      },
    },
  }),
  fx({
    name: 'cancel-for-update-autocommit',
    bug: true,
    why: 'SELECT FOR UPDATE without BEGIN: the lock is released when that statement commits',
    initial: 'pending',
    procs: [{ id: 'cancel', writer: 'cancel' }, { id: 'pay', writer: 'pay' }],
    once: [],
    writers: {
      async cancel({ db }) {
        const r = await db.query(`SELECT status FROM orders WHERE id = $1 FOR UPDATE`, [1]);
        if (r.rows[0].status !== 'pending') return;
        await db.query(`UPDATE orders SET status = 'cancelled' WHERE id = $1`, [1]);
      },
      async pay({ db }) {
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
      },
    },
  }),
  fx({
    name: 'double-refund-click',
    bug: true,
    why: 'two clicks both read paid and both issue the refund',
    initial: 'paid',
    procs: [{ id: 'click1', writer: 'refund' }, { id: 'click2', writer: 'refund' }],
    once: ['refund'],
    writers: {
      async refund({ db, effect }) {
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return;
        await effect('refund');
        await db.query(`UPDATE orders SET status = 'refunded' WHERE id = $1`, [1]);
      },
    },
  }),
  fx({
    name: 'refund-claim-then-effect',
    bug: false,
    why: 'the guarded update claims the transition; only the winner refunds',
    initial: 'paid',
    procs: [{ id: 'click1', writer: 'refund' }, { id: 'click2', writer: 'refund' }],
    once: ['refund'],
    writers: {
      async refund({ db, effect }) {
        const r = await db.query(`UPDATE orders SET status = 'refunded' WHERE id = $1 AND status = 'paid' RETURNING id`, [1]);
        if (r.rowCount === 1) await effect('refund');
      },
    },
  }),
  fx({
    name: 'ship-after-refund',
    bug: true,
    why: 'ship job reads paid, refund commits, ship job writes shipped over refunded',
    initial: 'paid',
    procs: [{ id: 'ship', writer: 'ship' }, { id: 'refund', writer: 'refund' }],
    once: ['refund', 'label'],
    writers: {
      async ship({ db, effect }) {
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return;
        await effect('label');
        await db.query(`UPDATE orders SET status = 'shipped' WHERE id = $1`, [1]);
      },
      async refund({ db, effect }) {
        const r = await db.query(`UPDATE orders SET status = 'refunded' WHERE id = $1 AND status = 'paid' RETURNING id`, [1]);
        if (r.rowCount === 1) await effect('refund');
      },
    },
  }),
  fx({
    name: 'ship-vs-refund-repeatable-read',
    bug: false,
    why: 'read-then-write, but under REPEATABLE READ the second writer gets a serialization failure',
    initial: 'paid',
    procs: [{ id: 'ship', writer: 'ship' }, { id: 'refund', writer: 'refund' }],
    once: [],
    writers: {
      async ship({ db }) {
        await db.query(`BEGIN ISOLATION LEVEL REPEATABLE READ`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'shipped' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
      async refund({ db }) {
        await db.query(`BEGIN ISOLATION LEVEL REPEATABLE READ`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'refunded' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
    },
  }),
  fx({
    name: 'ship-vs-refund-read-committed-tx',
    bug: true,
    why: 'the same code in an explicit READ COMMITTED transaction: a transaction alone is not a guard',
    initial: 'paid',
    procs: [{ id: 'ship', writer: 'ship' }, { id: 'refund', writer: 'refund' }],
    once: [],
    writers: {
      async ship({ db }) {
        await db.query(`BEGIN`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'shipped' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
      async refund({ db }) {
        await db.query(`BEGIN`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'refunded' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
    },
  }),
  fx({
    name: 'rr-retry-duplicates-label',
    bug: true,
    why: 'label is bought inside a REPEATABLE READ transaction that can fail with 40001 and be retried',
    initial: 'paid',
    procs: [{ id: 'job1', writer: 'ship' }, { id: 'job2', writer: 'ship' }],
    once: ['label'],
    writers: {
      async ship({ db, effect }) {
        for (let attempt = 0; attempt < 2; attempt++) {
          try {
            await db.query(`BEGIN ISOLATION LEVEL REPEATABLE READ`);
            const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
            if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
            await effect('label');
            await db.query(`UPDATE orders SET status = 'shipped' WHERE id = $1`, [1]);
            await db.query(`COMMIT`);
            return;
          } catch (e) {
            await db.query(`ROLLBACK`);
            if (e.code !== '40001') throw e;
          }
        }
      },
    },
  }),
  fx({
    name: 'rr-retry-effect-after-commit',
    bug: false,
    why: 'same retry loop, label bought only after the transition committed',
    initial: 'paid',
    procs: [{ id: 'job1', writer: 'ship' }, { id: 'job2', writer: 'ship' }],
    once: ['label'],
    writers: {
      async ship({ db, effect }) {
        for (let attempt = 0; attempt < 2; attempt++) {
          try {
            await db.query(`BEGIN ISOLATION LEVEL REPEATABLE READ`);
            const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
            if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
            await db.query(`UPDATE orders SET status = 'shipped' WHERE id = $1`, [1]);
            await db.query(`COMMIT`);
            await effect('label');
            return;
          } catch (e) {
            await db.query(`ROLLBACK`);
            if (e.code !== '40001') throw e;
          }
        }
      },
    },
  }),
  fx({
    name: 'webhook-dedup-in-tx',
    bug: false,
    why: 'event id inserted in the same transaction as the transition; receipt sent after commit',
    initial: 'pending',
    procs: [{ id: 'deliv1', writer: 'hook' }, { id: 'deliv2', writer: 'hook' }],
    once: ['receipt'],
    writers: {
      async hook({ db, effect }) {
        await db.query(`BEGIN`);
        const ins = await db.query(`INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT DO NOTHING`, ['evt_1']);
        if (ins.rowCount === 0) return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
        await db.query(`COMMIT`);
        await effect('receipt');
      },
    },
  }),
  fx({
    name: 'webhook-dedup-autocommit',
    bug: false,
    why: 'the autocommitted ON CONFLICT insert lets exactly one delivery through to the receipt',
    initial: 'pending',
    procs: [{ id: 'deliv1', writer: 'hook' }, { id: 'deliv2', writer: 'hook' }],
    once: ['receipt'],
    writers: {
      async hook({ db, effect }) {
        const seen = await db.query(`INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT DO NOTHING`, ['evt_1']);
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
        if (seen.rowCount === 0) return;
        await effect('receipt');
      },
    },
  }),
  fx({
    name: 'webhook-dedup-after-effect',
    bug: true,
    why: 'dedup row is committed only after the receipt, in a separate statement',
    initial: 'pending',
    procs: [{ id: 'deliv1', writer: 'hook' }, { id: 'deliv2', writer: 'hook' }],
    once: ['receipt'],
    writers: {
      async hook({ db, effect }) {
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'pending') return;
        await effect('receipt');
        await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'`, [1]);
        await db.query(`INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT DO NOTHING`, ['evt_1']);
      },
    },
  }),
  fx({
    name: 'serializable-rmw',
    bug: false,
    why: 'read-then-write under SERIALIZABLE: one transaction is aborted',
    initial: 'paid',
    procs: [{ id: 'ship', writer: 'ship' }, { id: 'refund', writer: 'refund' }],
    once: [],
    writers: {
      async ship({ db }) {
        await db.query(`BEGIN ISOLATION LEVEL SERIALIZABLE`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'shipped' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
      async refund({ db }) {
        await db.query(`BEGIN ISOLATION LEVEL SERIALIZABLE`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'paid') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'refunded' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
    },
  }),
  fx({
    name: 'three-way-pending',
    bug: true,
    why: 'cancel (rmw), pay webhook and a second redelivery: cancel lands on paid',
    initial: 'pending',
    procs: [{ id: 'cancel', writer: 'cancel' }, { id: 'pay1', writer: 'pay' }, { id: 'pay2', writer: 'pay' }],
    once: ['receipt'],
    writers: {
      async cancel({ db }) {
        await db.query(`BEGIN`);
        const r = await db.query(`SELECT status FROM orders WHERE id = $1`, [1]);
        if (r.rows[0].status !== 'pending') return db.query(`ROLLBACK`);
        await db.query(`UPDATE orders SET status = 'cancelled' WHERE id = $1`, [1]);
        await db.query(`COMMIT`);
      },
      async pay({ db, effect }) {
        const r = await db.query(`UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending' RETURNING id`, [1]);
        if (r.rowCount === 1) await effect('receipt');
      },
    },
  }),
];
