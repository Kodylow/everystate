// A function whose domain is a set of strings prints as a record only when every key is a name, as TLC
// prints it; otherwise as (k :> v @@ ...). The expected text is what Java TLC prints for the same module.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const bin = path.resolve(import.meta.dirname, '../target/release/everystate');
test('string-keyed functions print as TLC prints them', () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'everystate-print-'));
  const sets = ['{"72", "dup:72"}', '{"a", "b_1"}', '{"WF_x", "a"}', '{"IF", "1e5", "", "a b"}', '{"_", "9a"}', '{"WF_", "SF_"}'];
  fs.writeFileSync(path.join(dir, 'Fn.tla'), `---- MODULE Fn ----\nEXTENDS TLC\n${sets.map(s => `ASSUME PrintT([k \\in ${s} |-> 1])`).join('\n')}\nVARIABLE x\nInit == x = [k \\in {"72", "a"} |-> [k2 \\in {"n"} |-> 0]]\nNext == UNCHANGED x\nInv == DOMAIN x = {}\n====\n`);
  fs.writeFileSync(path.join(dir, 'Fn.cfg'), 'INIT Init\nNEXT Next\nINVARIANT Inv\n');
  const out = spawnSync(bin, ['Fn.tla'], { cwd: dir, encoding: 'utf8' }).stdout;
  fs.rmSync(dir, { recursive: true, force: true });
  assert.deepEqual(out.split('\n').filter(l => /^[[(]/.test(l)), [
    '("72" :> 1 @@ "dup:72" :> 1)',
    '[a |-> 1, b_1 |-> 1]',
    '("a" :> 1 @@ "WF_x" :> 1)',
    '("IF" :> 1 @@ "1e5" :> 1 @@ "" :> 1 @@ "a b" :> 1)',
    '("_" :> 1 @@ "9a" :> 1)',
    '[WF_ |-> 1, SF_ |-> 1]',
  ]);
  // in a state too (TLC orders the keys by when it first saw each string, so the order is not compared)
  assert.match(out, /^x = \(.*"72" :> \[n \|-> 0\].*\)$/m);
});
