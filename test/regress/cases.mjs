// Small specifications from bug reports, each with the result Java TLC gives (exit status, states generated,
// distinct states). test/regress.test.ts runs them with every evaluator setting.
const m = (name, ext, body) => `---- MODULE ${name} ----\nEXTENDS ${ext}\n${body}\n====\n`;
const INV = 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n';
// issue 10: a definition whose value is a lazy filtered set, first read inside Print, kept its first value
const stale = (R, Inv, extra = '') => m('T', 'TLC, FiniteSets, Naturals', `VARIABLE b\n${extra}\nR == ${R}\nId(x) == x\nInit == b = FALSE\nNext == b' = TRUE\nInv == ${Inv}`);
const P = 'Print(0, R = {})';
export const cases = [
  { name: 'issue18-cardinality-of-nested-filter', cfg: INV, tla: m('T', 'FiniteSets, Naturals', `Keys == {"p", "q"} \\X {"x", "y"}\nVARIABLE on\nInit == on = [k \\in Keys |-> FALSE]\nNext == \\E k \\in Keys : on' = [on EXCEPT ![k] = TRUE]\nOpen == {k \\in Keys : on[k]}\nInv == Cardinality({k \\in Open : k[1] = "p"}) <= 1`) },
  ...[['cross', '{k \\in {0} \\X {0} : b}'], ['tuple-pattern', '{<<x, y>> \\in {0} \\X {0} : b}'], ['subset', '{k \\in SUBSET {0} : b}'], ['fcnset', '{f \\in [{0} -> {0}] : b}'],
    ['recset', '{r \\in [a : {0}] : b}'], ['named-base', '{k \\in S : b}', 'S == {0} \\X {0}'], ['explicit', '{k \\in {0} : b}'], ['interval', '{k \\in 0..0 : b}']]
    .map(([n, R, extra]) => ({ name: 'issue10-print-' + n, cfg: INV, tla: stale(R, P, extra) })),
  ...[['printt', 'PrintT(R) /\\ R = {}'], ['cardinality', 'Print(0, Cardinality(R) = 0)'], ['exists', 'Print(0, ~\\E k \\in R : TRUE)'], ['plain', 'R = {}'], ['id', 'Id(R) = {}']]
    .map(([n, Inv]) => ({ name: 'issue10-inv-' + n, cfg: INV, tla: stale('{k \\in {0} \\X {0} : b}', Inv) })),
  // issue 3: a lazy filtered set assigned in Init reads a variable assigned by an earlier conjunct
  { name: 'issue3-init-filter', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a = TRUE\n        /\\ y = {row \\in {1, 2} \\X {3} : a}\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-in-definition', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nF == {row \\in {1, 2} \\X {3} : a}\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y = F\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-nested', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y = <<[f |-> {row \\in {1, 2} \\X {3} : a}], {{s \\in SUBSET {1} : a}}>>\nNext == UNCHANGED <<a, y>>`) },
  { name: 'issue3-init-filter-in-choice', cfg: 'INIT Init\nNEXT Next\n', tla: m('T', 'Naturals', `VARIABLES a, y\nInit == /\\ a \\in {TRUE, FALSE}\n        /\\ y \\in {{row \\in {1, 2} \\X {3} : a}, {}}\nNext == UNCHANGED <<a, y>>`) },
  // the same in a step, with the predicate on the old and on the new state
  { name: 'next-filter-of-old-state', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == /\\ n < 3 /\\ n' = n + 1\n        /\\ y' = {p \\in (0..3) \\X (0..1) : p[1] <= n}\nInv == Cardinality(y) = 2 * n`) },
  { name: 'next-filter-of-new-state', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == \\E d \\in 1..2 : /\\ n < 4 /\\ n' = n + d\n        /\\ y' = {p \\in (1..6) \\X (0..1) : p[1] <= n'}\nInv == Cardinality(y) = 2 * n`) },
  { name: 'filter-in-let-used-twice', cfg: INV, tla: m('T', 'Naturals, FiniteSets', `VARIABLES n, y\nInit == n = 0 /\\ y = {}\nNext == LET S == {p \\in (0..3) \\X (0..1) : p[1] < n'} IN /\\ n < 3 /\\ n' = n + 1 /\\ y' = S \\cup y\nLive == {p \\in (0..3) \\X (0..1) : p[1] < n}\nInv == y = Live /\\ Cardinality(Live) = 2 * n`) },
  { name: 'issue15-exists-over-filtered-function-set', cfg: 'SPECIFICATION Spec\nINVARIANT Sound\n', file: 'Issue15.tla' },
];
