// everystate race: find, prove and reproduce races between the writers of a Postgres row.
//
// The loop (counterexample-guided learning):
//   1. Learn each writer's program tree from real executions on Postgres (statements + answers).
//   2. Generate a TLA+ model: the trees composed with a model of Postgres's isolation and locking.
//   3. everystate checks every interleaving. Three outcomes:
//      - Explored is violated: the model reached an answer no real run has produced yet. Replay that
//        schedule on real Postgres to learn what the code does there; go to 2.
//      - A promise is violated: replay the schedule on real Postgres. If the real outcome breaks the
//        promise too, it is a confirmed race with an exact reproduction. If not, the real run teaches
//        the model what it got wrong; go to 2.
//      - Everything holds: every interleaving of the learned programs keeps the promises (a proof at
//        these bounds, relative to the Postgres model).
import { spawnSync } from 'node:child_process';
import { mkdirSync, writeFileSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execute } from './lib/harness.mjs';
import { Tree } from './lib/tree.mjs';
import { generate } from './lib/model.mjs';

const HERE = dirname(fileURLToPath(import.meta.url));
const ES = process.env.EVERYSTATE ?? join(HERE, '..', 'target', 'release', 'everystate');

function perms(xs) {
  if (xs.length <= 1) return [xs];
  return xs.flatMap((x, i) => perms([...xs.slice(0, i), ...xs.slice(i + 1)]).map((r) => [x, ...r]));
}

function check(fx, tree, dir, round) {
  const { tla, cfg, unmodelled } = generate(fx, tree, { name: 'Race' });
  writeFileSync(join(dir, 'Race.tla'), tla);
  writeFileSync(join(dir, 'Race.cfg'), cfg);
  const t0 = Date.now();
  const r = spawnSync(ES, ['-json', '-workers', '1', join(dir, 'Race.tla')], { encoding: 'utf8', maxBuffer: 1 << 28 });
  const line = r.stdout.trim().split('\n').pop();
  let res;
  try {
    res = JSON.parse(line);
  } catch {
    throw new Error(`everystate failed (round ${round}):\n${r.stdout}\n${r.stderr}`);
  }
  res.ms = Date.now() - t0;
  res.unmodelled = unmodelled;
  return res;
}

/** The process that took each step of a counterexample, from the `who` variable. */
const scheduleOf = (trace) => trace.slice(1).map((s) => s.values.who);

function learn(tree, real) {
  let added = 0;
  for (const p of real.paths) added += tree.add(p.writer, p.steps);
  return added;
}

export async function race(fx, { maxRounds = 40, outDir = join(HERE, 'out', fx.name), log = () => {} } = {}) {
  mkdirSync(outDir, { recursive: true });
  const t0 = Date.now();
  const tree = new Tree();
  const stats = { pgRuns: 0, checks: 0, checkMs: 0, states: 0 };
  const run = async (opts) => {
    stats.pgRuns++;
    return execute(fx, { initial: fx.initial, procs: fx.procs, ...opts });
  };

  // Seed: every serial order of the processes (no interleaving at all).
  for (const order of perms(fx.procs.map((p) => p.id))) learn(tree, await run({ serial: order }));
  log(`seeded ${tree.size()} nodes from ${stats.pgRuns} serial runs`);

  const unconfirmed = [];
  for (let round = 1; round <= maxRounds; round++) {
    const res = check(fx, tree, outDir, round);
    stats.checks++;
    stats.checkMs += res.ms;
    stats.states = res.distinct;
    if (res.unmodelled.length) {
      return finish({ verdict: 'unsupported', reason: res.unmodelled.map((u) => `${u.why}: ${u.sql}`).join('; ') });
    }
    if (res.status === 'ok') {
      return finish({ verdict: 'safe', proof: { distinct: res.distinct, rounds: round, procs: fx.procs.map((p) => p.id) } });
    }
    if (res.status !== 'invariant') throw new Error(`unexpected result ${res.status}: ${res.message ?? ''}`);
    const schedule = scheduleOf(res.trace);
    const real = await run({ schedule });
    const added = learn(tree, real);
    if (res.name === 'Explored') {
      log(`round ${round}: model reached unexplored behaviour after ${schedule.length} steps; real replay added ${added} nodes`);
      if (added === 0) return finish({ verdict: 'stuck', reason: `replay of ${schedule.join(' ')} taught nothing new`, real });
      continue;
    }
    // A promise is broken in the model: does real Postgres agree?
    if (real.violations.length && !real.divergence) {
      return finish({ verdict: 'race', property: res.name, schedule, trace: res.trace, real, story: story(fx, real, schedule) });
    }
    unconfirmed.push({ property: res.name, schedule, divergence: real.divergence, added });
    log(`round ${round}: model says ${res.name} breaks via ${schedule.join(' ')}, real Postgres disagrees (${real.divergence ?? 'no violation'}); learned ${added} nodes`);
    if (added === 0) return finish({ verdict: 'model-mismatch', property: res.name, schedule, real, divergence: real.divergence });
  }
  return finish({ verdict: 'incomplete', reason: `no verdict in ${maxRounds} rounds` });

  function finish(v) {
    const out = { fixture: fx.name, ...v, unconfirmed, stats: { ...stats, nodes: tree.size(), ms: Date.now() - t0 }, dir: outDir };
    writeFileSync(join(outDir, 'verdict.json'), JSON.stringify(out, (k, x) => (k === 'paths' || k === 'log' ? undefined : x), 2));
    if (v.verdict === 'race') writeFileSync(join(outDir, 'repro.mjs'), reproScript(fx, v.schedule));
    return out;
  }
}

/** The counterexample as the code's own story: who ran which statement and what Postgres answered. */
function story(fx, real, schedule) {
  const lines = [];
  for (const e of real.log) {
    const ir = e.ir;
    const what =
      ir.k === 'select' ? `reads status${ir.fu ? ' FOR UPDATE' : ''} -> ${e.obs}` :
      ir.k === 'update' ? `UPDATE status = '${ir.to}'${ir.guard ? ` WHERE status ${ir.guard.not ? 'NOT IN' : 'IN'} (${(ir.guard.not ?? ir.guard).join(', ')})` : ' (no status guard)'} -> ${e.obs === 'n1' ? '1 row' : e.obs === 'n0' ? '0 rows' : e.obs}` :
      ir.k === 'insert' ? `INSERT ${ir.key}${ir.onc ? ' ON CONFLICT DO NOTHING' : ''} -> ${e.obs}` :
      ir.k === 'effect' ? `*** ${ir.name.toUpperCase()} (side effect) ***` :
      ir.k === 'begin' ? `BEGIN (${ir.iso})` :
      ir.k === 'commit' ? `COMMIT -> ${e.obs}` :
      ir.k === 'disconnect' ? null : ir.k.toUpperCase();
    if (what) lines.push(`${e.w.padEnd(8)} ${what}`);
  }
  lines.push(`final status: ${real.out.final}; transitions: ${real.out.audit.map(([a, b]) => `${a}->${b}`).join(', ')}`);
  lines.push(`effects: ${JSON.stringify(real.out.effects)}`);
  lines.push(`BROKEN: ${real.violations.join('; ')}`);
  return lines.join('\n');
}

function reproScript(fx, schedule) {
  return `// Deterministic reproduction of a race in fixture ${fx.name}, found by everystate race.
// Replays this exact interleaving against real Postgres and fails if the promise breaks.
import { execute } from '../../lib/harness.mjs';
import { fixtures } from '../../fixtures/index.mjs';
let heldout = []; try { heldout = (await import('../../heldout/heldout.mjs')).heldout; } catch {}
const fx = [...fixtures, ...heldout].find((f) => f.name === ${JSON.stringify(fx.name)});
const schedule = ${JSON.stringify(schedule)};
const r = await execute(fx, { initial: fx.initial, procs: fx.procs, schedule });
if (r.violations.length) { console.log('REPRODUCED:', r.violations.join('; ')); process.exit(1); }
console.log('not reproduced'); process.exit(0);
`;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const names = process.argv.slice(2);
  const { fixtures } = await import('./fixtures/index.mjs');
  let heldout = [];
  try { heldout = (await import('./heldout/heldout.mjs')).heldout; } catch {}
  const all = [...fixtures, ...heldout];
  for (const fx of names.length ? all.filter((f) => names.includes(f.name)) : fixtures) {
    const v = await race(fx, { log: (m) => console.error(`  ${m}`) });
    console.log(`\n== ${fx.name}: ${v.verdict.toUpperCase()}  (${v.stats.ms} ms, ${v.stats.pgRuns} Postgres runs, ${v.stats.checks} model checks, ${v.stats.states} states)`);
    if (v.story) console.log(v.story);
    if (v.reason) console.log(v.reason);
  }
}
