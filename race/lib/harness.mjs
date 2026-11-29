// Runs a fixture's writers against real Postgres, one SQL statement at a time, in an order we choose.
// Every statement and side effect a writer performs is a gate: the writer waits there until the
// scheduler releases it. The scheduler records what each statement returned (the observation),
// which is what the learner turns into a model and what replay compares with the model.
import pg from 'pg';
import { classify } from './sqlir.mjs';

export const PG = {
  host: process.env.PGHOST ?? 'localhost',
  user: process.env.PGUSER ?? 'postgres',
  password: process.env.PGPASSWORD ?? 'postgres',
  database: process.env.PGDATABASE ?? 'shop',
  port: Number(process.env.PGPORT ?? 5432),
};

export class BlockedError extends Error {}

function observe(ir, res, err) {
  if (err) return `err:${err.code ?? 'unknown'}`;
  switch (ir.k) {
    case 'select':
      return res.rowCount === 0 ? 'none' : String(Object.values(res.rows[0])[0]);
    case 'update':
    case 'insert':
      return `n${res.rowCount}`;
    case 'commit':
      return res.command === 'ROLLBACK' ? 'rolledback' : 'ok';
    default:
      return 'ok';
  }
}

/** A gate a writer is parked at: the next step it wants to take. */
class Writer {
  constructor(id, fn) {
    this.id = id;
    this.fn = fn;
    this.steps = []; // { ir, obs }
    this.parked = null; // { ir, release() }
    this.done = false;
    this.error = null;
    this.waiters = [];
  }
  wake() {
    const w = this.waiters;
    this.waiters = [];
    for (const f of w) f();
  }
  /** Resolves when the writer is parked at a gate or finished. */
  ready() {
    if (this.parked || this.done) return Promise.resolve();
    return new Promise((r) => this.waiters.push(r));
  }
}

export class Run {
  constructor(fixture, { jitter = 0 } = {}) {
    this.fx = fixture;
    this.jitter = jitter; // stress mode: no gates, a random pause before every step instead
    this.writers = new Map();
    this.effects = {};
    this.log = []; // [{ w, ir, obs }] in completion order
  }

  async open() {
    this.admin = new pg.Client(PG);
    await this.admin.connect();
  }
  async close() {
    await this.admin.end();
  }

  /** Recreates the schema and the one row the machine lives on, in the given status. */
  async reset(status) {
    await this.admin.query(`SET client_min_messages = warning`);
    await this.fx.setup(this.admin);
    const { table, col } = this.fx;
    await this.admin.query(`DROP TABLE IF EXISTS race_audit`);
    await this.admin.query(`CREATE TABLE race_audit (seq bigserial primary key, old text, new text)`);
    await this.admin.query(`CREATE OR REPLACE FUNCTION race_audit_fn() RETURNS trigger AS $$
      BEGIN INSERT INTO race_audit(old, new) VALUES (OLD.${col}::text, NEW.${col}::text); RETURN NEW; END $$ LANGUAGE plpgsql`);
    await this.admin.query(`CREATE TRIGGER race_audit_tr AFTER UPDATE ON ${table} FOR EACH ROW
      WHEN (OLD.${col} IS DISTINCT FROM NEW.${col}) EXECUTE FUNCTION race_audit_fn()`);
    await this.fx.seed(this.admin, status);
  }

  /** Starts every process; each runs until its first gate. procs: [{ id, writer }] */
  async start(procs) {
    this.unique = await uniqueTables(this.admin);
    for (const { id, writer } of procs) {
      const w = new Writer(id, this.fx.writers[writer]);
      w.writer = writer;
      this.writers.set(id, w);
    }
    for (const w of this.writers.values()) this.launch(w);
    await Promise.all([...this.writers.values()].map((w) => w.ready()));
  }

  launch(w) {
    const self = this;
    const client = new pg.Client(PG);
    w.client = client;
    const gate = (ir) =>
      new Promise((release) => {
        w.parked = { ir, release };
        w.wake();
      });
    const step = async (ir, exec) => {
      if (self.jitter) await new Promise((r) => setTimeout(r, Math.random() * self.jitter));
      else await gate(ir);
      w.inflight = ir;
      let res, err;
      try {
        res = await exec();
      } catch (e) {
        err = e;
      }
      const obs = observe(ir, res, err);
      w.steps.push({ ir, obs });
      self.log.push({ w: w.id, ir, obs });
      w.inflight = null;
      w.lastObs = obs;
      w.wake();
      if (err) throw err;
      return res;
    };
    const ctx = {
      db: {
        query: (sql, params = []) => step(classify(sql, params, self.fx, self.unique), () => client.query(sql, params)),
      },
      effect: (name) => step({ k: 'effect', name }, async () => {
        self.effects[name] = (self.effects[name] ?? 0) + 1;
      }),
    };
    (async () => {
      await client.connect();
      w.pid = client.processID;
      try {
        await w.fn(ctx);
      } catch (e) {
        if (!String(e.code ?? '').match(/^(40001|40P01|23505|25P02)$/)) w.error = e;
      }
      // Ending the session is a step too: Postgres rolls back an open transaction and frees its locks.
      await step({ k: 'disconnect' }, () => client.end());
      w.done = true;
      w.wake();
    })();
  }

  /** Releases one process's next step and waits until it completes or blocks on a lock. */
  async stepOne(id, { allowBlock = false } = {}) {
    const w = this.writers.get(id);
    await w.ready();
    if (w.done) throw new Error(`schedule asks ${id} to step, but it has finished`);
    const { release } = w.parked;
    w.parked = null;
    const before = w.steps.length;
    release();
    while (true) {
      if (w.steps.length > before) return w.steps[w.steps.length - 1];
      if (w.pid && (await this.isWaiting(w.pid))) {
        if (allowBlock) return null;
        throw new BlockedError(`${id} blocked on a lock`);
      }
      await new Promise((r) => setTimeout(r, 2));
    }
  }

  async isWaiting(pid) {
    const r = await this.admin.query(`SELECT wait_event_type FROM pg_stat_activity WHERE pid = $1`, [pid]);
    return r.rows[0]?.wait_event_type === 'Lock';
  }

  /** Runs everything to completion: round-robin, one step each, stepping around blocked processes. */
  async finish(first) {
    const ids = [...this.writers.keys()];
    if (first) ids.sort((a, b) => (a === first ? -1 : b === first ? 1 : 0));
    for (let guard = 0; guard < 10000; guard++) {
      const live = ids.filter((i) => !this.writers.get(i).done);
      if (live.length === 0) return;
      let progressed = false;
      for (const id of live) {
        const w = this.writers.get(id);
        if (w.inflight) continue; // blocked statement, still waiting for its lock
        if (!w.parked) {
          await Promise.race([w.ready(), new Promise((r) => setTimeout(r, 20))]);
          if (!w.parked) continue;
        }
        await this.stepOne(id, { allowBlock: true });
        progressed = true;
      }
      if (!progressed) await new Promise((r) => setTimeout(r, 10));
    }
    throw new Error('finish: no progress');
  }

  async waitAll() {
    while ([...this.writers.values()].some((w) => !w.done)) await new Promise((r) => setTimeout(r, 2));
  }

  /** What actually happened to the row and to the outside world. */
  async outcome() {
    const audit = (await this.admin.query(`SELECT old, new FROM race_audit ORDER BY seq`)).rows.map((r) => [r.old, r.new]);
    const cur = await this.admin.query(`SELECT ${this.fx.col} AS s FROM ${this.fx.table} WHERE id = 1`);
    return { audit, final: cur.rows[0]?.s ?? null, effects: { ...this.effects } };
  }
}

/** Violations of the fixture's promises in a real outcome. */
export function violations(fx, out) {
  const v = [];
  const legal = new Set(fx.edges.map(([a, b]) => `${a}->${b}`));
  for (const [a, b] of out.audit) if (!legal.has(`${a}->${b}`)) v.push(`illegal transition ${a} -> ${b}`);
  for (const e of fx.once ?? []) if ((out.effects[e] ?? 0) > 1) v.push(`${e} happened ${out.effects[e]} times`);
  return v;
}

async function uniqueTables(admin) {
  const r = await admin.query(`SELECT tablename, indexdef FROM pg_indexes WHERE schemaname = 'public' AND indexdef ILIKE 'CREATE UNIQUE%'`);
  const m = {};
  for (const row of r.rows) (m[row.tablename] ??= []).push(row.indexdef);
  return m;
}

/** One complete execution: reset, start, drive the schedule, finish, report. */
export async function execute(fx, { initial, procs, schedule = [], finishFirst, jitter = 0, serial = null }) {
  const run = new Run(fx, { jitter });
  await run.open();
  try {
    await run.reset(initial);
    let divergence = null;
    if (jitter) {
      await run.start(procs);
      await run.waitAll();
    } else if (serial) {
      await run.start(procs);
      for (const id of serial) {
        const w = run.writers.get(id);
        while (!w.done) {
          await w.ready();
          if (w.done) break;
          await run.stepOne(id);
        }
      }
    } else {
      await run.start(procs);
      for (const id of schedule) {
        try {
          await run.stepOne(id);
        } catch (e) {
          if (e instanceof BlockedError) {
            divergence = e.message;
            break;
          }
          throw e;
        }
      }
      await run.finish(finishFirst);
    }
    await run.waitAll();
    const out = await run.outcome();
    const paths = [...run.writers.values()].map((w) => ({ id: w.id, writer: w.writer, steps: w.steps, error: w.error?.message }));
    return { out, paths, log: run.log, divergence, violations: violations(fx, out) };
  } finally {
    await run.close();
  }
}
