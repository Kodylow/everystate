const ORDER_EDGES = [['pending', 'paid'], ['pending', 'cancelled'], ['paid', 'shipped'], ['paid', 'refunded']];
const orders = {
  table: 'orders', col: 'status', edges: ORDER_EDGES,
  async setup(db) {
    await db.query("DROP TABLE IF EXISTS orders, processed_events, shipments CASCADE");
    await db.query("CREATE TABLE orders (id int primary key, status text not null, note text)");
    await db.query("CREATE TABLE processed_events (event_id text primary key)");
    await db.query("CREATE TABLE shipments (order_id int primary key, carrier text)");
  },
  async seed(db, status) {
    await db.query("INSERT INTO orders (id, status) VALUES (1, $1)", [status]);
  },
};
const fx = (o) => ({ ...orders, ...o });

export const heldout = [
  fx({
    name: 'admin-lock-without-transaction',
    bug: true,
    why: 'Both autocommit FOR UPDATE reads can see pending; cancellation can commit before the stale payment writes cancelled to paid.',
    initial: 'pending',
    procs: [{ id: 'cashier', writer: 'capture' }, { id: 'support', writer: 'cancel' }],
    once: ['receipt'],
    writers: {
      async capture({ db, effect }) {
        const r = await db.query("SELECT status FROM orders WHERE id = $1 FOR UPDATE", [1]);
        if (r.rows[0].status !== 'pending') return;
        await db.query("UPDATE orders SET status = 'paid' WHERE id = $1", [1]);
        await effect('receipt');
      },
      async cancel({ db }) {
        const r = await db.query("SELECT status FROM orders WHERE id = $1 FOR UPDATE", [1]);
        if (r.rows[0].status !== 'pending') return;
        await db.query("UPDATE orders SET status = 'cancelled' WHERE id = $1", [1]);
      },
    },
  }),
  fx({
    name: 'refund-excludes-only-its-own-terminal-state',
    bug: true,
    why: 'Refund can read paid, shipping can commit, and the negative refund guard still accepts shipped, committing shipped to refunded.',
    initial: 'paid',
    procs: [{ id: 'returns-desk', writer: 'refund' }, { id: 'warehouse', writer: 'ship' }],
    once: ['refund', 'label'],
    writers: {
      async refund({ db, effect }) {
        const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
        if (r.rows[0].status !== 'paid') return;
        const changed = await db.query("UPDATE orders SET status = 'refunded' WHERE id = $1 AND status <> 'refunded' RETURNING id", [1]);
        if (changed.rowCount === 1) await effect('refund');
      },
      async ship({ db, effect }) {
        const changed = await db.query("UPDATE orders SET status = 'shipped' WHERE id = $1 AND status = 'paid' RETURNING id", [1]);
        if (changed.rowCount === 1) await effect('label');
      },
    },
  }),
  fx({
    name: 'receipt-before-webhook-claim',
    bug: true,
    why: 'Two transactions can read pending and both send receipts before contending on the event key; the losing insert rolls back but cannot retract its receipt.',
    initial: 'pending',
    procs: [{ id: 'delivery-a', writer: 'paymentWebhook' }, { id: 'delivery-b', writer: 'paymentWebhook' }],
    once: ['receipt'],
    writers: {
      async paymentWebhook({ db, effect }) {
        await db.query("BEGIN");
        try {
          const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
          if (r.rows[0].status !== 'pending') {
            await db.query("COMMIT");
            return;
          }
          await effect('receipt');
          await db.query("INSERT INTO processed_events (event_id) VALUES ($1)", ['payment:order:1']);
          await db.query("UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending'", [1]);
          await db.query("COMMIT");
        } catch (err) {
          await db.query("ROLLBACK");
          if (err.code !== '23505') throw err;
        }
      },
    },
  }),
  fx({
    name: 'snapshot-shipping-precommit-label',
    bug: true,
    why: 'Both repeatable-read workers can buy a label from paid snapshots; one later gets 40001, which rolls back its status write but not its label purchase.',
    initial: 'paid',
    procs: [{ id: 'fulfillment-a', writer: 'fulfill' }, { id: 'fulfillment-b', writer: 'fulfill' }],
    once: ['label'],
    writers: {
      async fulfill({ db, effect }) {
        await db.query("BEGIN ISOLATION LEVEL REPEATABLE READ");
        try {
          const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
          if (r.rows[0].status !== 'paid') {
            await db.query("COMMIT");
            return;
          }
          await effect('label');
          await db.query("UPDATE orders SET status = 'shipped' WHERE id = $1 AND status = 'paid'", [1]);
          await db.query("COMMIT");
        } catch (err) {
          await db.query("ROLLBACK");
          if (err.code !== '40001') throw err;
        }
      },
    },
  }),
  fx({
    name: 'delivery-id-is-not-refund-id',
    bug: true,
    why: 'Both distinct deliveries can read paid and claim different event keys; the second guarded update changes nothing but still dispatches a second refund.',
    initial: 'paid',
    procs: [{ id: 'original', writer: 'original' }, { id: 'provider-reissue', writer: 'reissued' }],
    once: ['refund'],
    writers: {
      async original({ db, effect }) {
        await db.query("BEGIN");
        const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
        if (r.rows[0].status !== 'paid') {
          await db.query("COMMIT");
          return;
        }
        const claim = await db.query("INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT DO NOTHING", ['refund-delivery:original']);
        if (claim.rowCount === 0) {
          await db.query("COMMIT");
          return;
        }
        await db.query("UPDATE orders SET status = 'refunded' WHERE id = $1 AND status = 'paid'", [1]);
        await db.query("COMMIT");
        await effect('refund');
      },
      async reissued({ db, effect }) {
        await db.query("BEGIN");
        const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
        if (r.rows[0].status !== 'paid') {
          await db.query("COMMIT");
          return;
        }
        const claim = await db.query("INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT DO NOTHING", ['refund-delivery:reissued']);
        if (claim.rowCount === 0) {
          await db.query("COMMIT");
          return;
        }
        await db.query("UPDATE orders SET status = 'refunded' WHERE id = $1 AND status = 'paid'", [1]);
        await db.query("COMMIT");
        await effect('refund');
      },
    },
  }),
  fx({
    name: 'checkout-compare-and-set',
    bug: false,
    why: 'READ COMMITTED rechecks pending after lock waits, so exactly one guarded transition can win and only its rowCount authorizes an effect.',
    initial: 'pending',
    procs: [{ id: 'pay-click-a', writer: 'pay' }, { id: 'pay-click-b', writer: 'pay' }, { id: 'cancel-click', writer: 'cancel' }],
    once: ['receipt', 'cancellation-email'],
    writers: {
      async pay({ db, effect }) {
        const r = await db.query("UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending' RETURNING id", [1]);
        if (r.rowCount === 1) await effect('receipt');
      },
      async cancel({ db, effect }) {
        const r = await db.query("UPDATE orders SET status = 'cancelled' WHERE id = $1 AND status = 'pending' RETURNING id", [1]);
        if (r.rowCount === 1) await effect('cancellation-email');
      },
    },
  }),
  fx({
    name: 'cashier-keeps-the-lock-until-commit',
    bug: false,
    why: 'The transaction retains the row lock through its unconditional update; the next locking reader sees paid and cannot send another receipt.',
    initial: 'pending',
    procs: [{ id: 'register-a', writer: 'capture' }, { id: 'register-b', writer: 'capture' }],
    once: ['receipt'],
    writers: {
      async capture({ db, effect }) {
        await db.query("BEGIN");
        const r = await db.query("SELECT status FROM orders WHERE id = $1 FOR UPDATE", [1]);
        if (r.rows[0].status !== 'pending') {
          await db.query("COMMIT");
          return;
        }
        await db.query("UPDATE orders SET status = 'paid' WHERE id = $1", [1]);
        await db.query("COMMIT");
        await effect('receipt');
      },
    },
  }),
  fx({
    name: 'payment-event-claim-before-work',
    bug: false,
    why: 'The unique event insert waits for an uncommitted claimant; only the insert winner attempts the guarded transition and its committed rowCount gates the receipt.',
    initial: 'pending',
    procs: [{ id: 'webhook-a', writer: 'applyPayment' }, { id: 'webhook-b', writer: 'applyPayment' }],
    once: ['receipt'],
    writers: {
      async applyPayment({ db, effect }) {
        await db.query("BEGIN");
        const claim = await db.query("INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT DO NOTHING", ['payment-captured:1']);
        if (claim.rowCount === 0) {
          await db.query("COMMIT");
          return;
        }
        const changed = await db.query("UPDATE orders SET status = 'paid' WHERE id = $1 AND status = 'pending' RETURNING id", [1]);
        await db.query("COMMIT");
        if (changed.rowCount === 1) await effect('receipt');
      },
    },
  }),
  fx({
    name: 'bounded-snapshot-retry-defers-label',
    bug: false,
    why: 'A stale repeatable-read update aborts and retries without an effect; only a committed paid-to-shipped winner buys a label, even with a concurrent refund.',
    initial: 'paid',
    procs: [{ id: 'ship-job-a', writer: 'ship' }, { id: 'ship-job-b', writer: 'ship' }, { id: 'return-job', writer: 'refund' }],
    once: ['label', 'refund'],
    writers: {
      async ship({ db, effect }) {
        for (let attempt = 0; attempt < 2; attempt++) {
          let changed;
          await db.query("BEGIN ISOLATION LEVEL REPEATABLE READ");
          try {
            const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
            if (r.rows[0].status !== 'paid') {
              await db.query("COMMIT");
              return;
            }
            changed = await db.query("UPDATE orders SET status = 'shipped' WHERE id = $1 AND status = 'paid' RETURNING id", [1]);
            await db.query("COMMIT");
          } catch (err) {
            await db.query("ROLLBACK");
            if (err.code === '40001' || err.code === '40P01') continue;
            throw err;
          }
          if (changed.rowCount === 1) await effect('label');
          return;
        }
      },
      async refund({ db, effect }) {
        const r = await db.query("UPDATE orders SET status = 'refunded' WHERE id = $1 AND status = 'paid' RETURNING id", [1]);
        if (r.rowCount === 1) await effect('refund');
      },
    },
  }),
  fx({
    name: 'durable-shipment-slot-before-label',
    bug: false,
    why: 'The autocommit shipment insert elects one label buyer and the paid-only update preserves edges; a refund may leave an unused label, which is not a promised invariant.',
    initial: 'paid',
    procs: [{ id: 'packing-a', writer: 'reserveAndShip' }, { id: 'packing-b', writer: 'reserveAndShip' }, { id: 'refund-request', writer: 'refund' }],
    once: ['label', 'refund'],
    writers: {
      async reserveAndShip({ db, effect }) {
        const r = await db.query("SELECT status FROM orders WHERE id = $1", [1]);
        if (r.rows[0].status !== 'paid') return;
        const slot = await db.query("INSERT INTO shipments (order_id, carrier) VALUES ($1, $2) ON CONFLICT DO NOTHING", [1, 'postal']);
        if (slot.rowCount === 0) return;
        await effect('label');
        await db.query("UPDATE orders SET status = 'shipped' WHERE id = $1 AND status = 'paid'", [1]);
      },
      async refund({ db, effect }) {
        const r = await db.query("UPDATE orders SET status = 'refunded' WHERE id = $1 AND status = 'paid' RETURNING id", [1]);
        if (r.rowCount === 1) await effect('refund');
      },
    },
  }),
];