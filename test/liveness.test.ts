// Fairness written out by hand as []<>~G \/ []<><<A>>_v (issue 19). A conjunction of n such conditions must
// not be expanded into 2^n cases: like TLC, []<>p \/ []<>q is checked as []<>(p \/ q). The verdicts of
// HandFair.tla are the ones Java TLC gives.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
function check(spec: string, cfg: string) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-liveness-'));
  fs.copyFileSync(path.join(here, 'liveness', spec + '.tla'), path.join(dir, spec + '.tla'));
  fs.writeFileSync(path.join(dir, spec + '.cfg'), cfg);
  const r = spawnSync(bin, [spec + '.tla'], { cwd: dir, encoding: 'utf8' });
  fs.rmSync(dir, { recursive: true, force: true });
  return r;
}
for (const k of [3, 17, 24, 40]) {
  test(`${k} hand-written fairness conditions`, () => {
    const r = check('ManyFair', `SPECIFICATION Spec\nCONSTANT K = ${k}\nPROPERTY Done\nCHECK_DEADLOCK FALSE\n`);
    assert.equal(r.status, 0, r.stdout);
    assert.match(r.stdout, new RegExp(`${k + 1} states generated, 2 distinct states found`));
  });
}
const VERDICTS: [string, number, number][] = [['P1', 0, 0], ['P2', 0, 0], ['P3', 13, 3], ['P4', 13, 2], ['P5', 0, 0], ['P6', 13, 3], ['P7', 0, 0]];
for (const [prop, status, states] of VERDICTS) {
  test(`HandFair ${prop}`, () => {
    const r = check('HandFair', `SPECIFICATION Spec\nCONSTANT K = 2\nPROPERTY ${prop}\nCHECK_DEADLOCK FALSE\n`);
    assert.equal(r.status, status, r.stdout);
    assert.match(r.stdout, /15 states generated, 6 distinct states found/);
    // the counterexample has as many states as TLC's
    assert.equal((r.stdout.match(/^State \d+: </gm) ?? []).length, states);
  });
}
