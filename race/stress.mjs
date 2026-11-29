// Ground truth by brute force: run each fixture N times with random pauses before every statement
// and count runs whose real outcome breaks a promise. Independent of the model.
// Usage: node stress.mjs [runs=150] [jitterMs=6] [fixture-name...]
const SET = process.env.SET ?? 'train';
const { fixtures } = SET === 'heldout' ? { fixtures: (await import('./heldout/heldout.mjs')).heldout } : await import('./fixtures/index.mjs');
import { execute } from './lib/harness.mjs';

const [runsArg, jitterArg, ...names] = process.argv.slice(2);
const runs = Number(runsArg ?? 150);
const jitter = Number(jitterArg ?? 6);
const pick = names.length ? fixtures.filter((f) => names.includes(f.name)) : fixtures;
const out = {};
for (const fx of pick) {
  const t0 = Date.now();
  let bad = 0;
  let first = null;
  for (let i = 0; i < runs; i++) {
    const r = await execute(fx, { initial: fx.initial, procs: fx.procs, jitter });
    if (r.violations.length) {
      bad++;
      first ??= { run: i + 1, violations: r.violations };
    }
  }
  out[fx.name] = { label: fx.bug, runs, bad, firstBadRun: first?.run ?? null, ms: Date.now() - t0, example: first?.violations };
  console.error(`${fx.name.padEnd(34)} bug=${String(fx.bug).padEnd(5)} ${bad}/${runs} bad  first@${first?.run ?? '-'}  ${Date.now() - t0}ms`);
}
console.log(JSON.stringify(out));
