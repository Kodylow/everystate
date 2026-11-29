// The judge. For every fixture: run everystate race, then check its verdict independently.
//  - A RACE counts only if its reproduction breaks the promise again on a fresh real Postgres run.
//  - Ground truth is the fixture label; stress testing (stress.mjs) cross-checks labels separately.
// Usage: SET=train|heldout node eval.mjs
import { execute } from './lib/harness.mjs';
import { race } from './race.mjs';

const SET = process.env.SET ?? 'train';
const fixtures = SET === 'heldout' ? (await import('./heldout/heldout.mjs')).heldout : (await import('./fixtures/index.mjs')).fixtures;
const rows = [];
for (const fx of fixtures) {
  const v = await race(fx);
  let confirmed = false;
  if (v.verdict === 'race') {
    const again = await execute(fx, { initial: fx.initial, procs: fx.procs, schedule: v.schedule });
    confirmed = again.violations.length > 0;
  }
  const said = v.verdict === 'race' ? true : v.verdict === 'safe' ? false : null;
  const ok = said === fx.bug && (!fx.bug || confirmed);
  rows.push({ name: fx.name, label: fx.bug, verdict: v.verdict, confirmed, ok, ms: v.stats.ms, pgRuns: v.stats.pgRuns });
  console.error(`${ok ? 'PASS' : 'FAIL'} ${fx.name.padEnd(44)} label=${fx.bug ? 'bug ' : 'safe'} verdict=${v.verdict}${v.verdict === 'race' ? (confirmed ? ' (re-confirmed)' : ' (NOT re-confirmed)') : ''} ${v.stats.ms}ms ${v.stats.pgRuns} pg runs`);
}
const bugs = rows.filter((r) => r.label);
const safe = rows.filter((r) => !r.label);
const summary = {
  set: SET,
  score: `${rows.filter((r) => r.ok).length}/${rows.length}`,
  bugsFoundAndConfirmed: `${bugs.filter((r) => r.ok).length}/${bugs.length}`,
  falseAlarms: safe.filter((r) => r.verdict === 'race').length,
  safeProved: `${safe.filter((r) => r.ok).length}/${safe.length}`,
  totalMs: rows.reduce((a, r) => a + r.ms, 0),
};
console.log(JSON.stringify(summary));
