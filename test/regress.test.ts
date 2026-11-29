// Regression specifications from bug reports (test/regress/cases.mjs): every evaluator setting must give
// the exit status and the state counts that Java TLC gives (test/regress/expected.json).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { cases } from './regress/cases.mjs';

const here = import.meta.dirname;
const bin = path.resolve(here, '../target/release/everystate');
const expected = JSON.parse(fs.readFileSync(path.join(here, 'regress/expected.json'), 'utf8'));
const SETTINGS: [string, Record<string, string>, string[]][] = [
  ['default', {}, []],
  ['tree-walker', { EVERYSTATE_EVAL: 'tree' }, []],
  ['no step cache', { EVERYSTATE_STEP_CACHE: 'off' }, []],
  ['step cache forced', { EVERYSTATE_STEP_CACHE: 'always' }, []],
  ['2 workers', {}, ['-workers', '2']],
];
for (const c of cases as { name: string; cfg: string; tla?: string; file?: string }[]) {
  test(c.name, () => {
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-regress-'));
    const tla = c.file ? fs.readFileSync(path.join(here, 'regress', c.file), 'utf8') : c.tla!;
    const name = /MODULE (\w+)/.exec(tla)![1];
    fs.writeFileSync(path.join(dir, name + '.tla'), tla);
    fs.writeFileSync(path.join(dir, name + '.cfg'), c.cfg);
    for (const [label, env, args] of SETTINGS) {
      const r = spawnSync(bin, [...args, name + '.tla'], { cwd: dir, encoding: 'utf8', env: { ...process.env, ...env } });
      const g = /(\d+) states generated, (\d+) distinct/.exec(r.stdout);
      assert.deepEqual({ exit: r.status, generated: g ? +g[1] : null, distinct: g ? +g[2] : null }, expected[c.name], label);
    }
    fs.rmSync(dir, { recursive: true, force: true });
  });
}
