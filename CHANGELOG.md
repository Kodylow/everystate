# everystate

## 0.4.2

### Patch Changes

- e8c5020: A function whose domain is a set of strings prints in record form only when every key is a name, as TLC does; otherwise as `("72" :> 1 @@ ...)`. The old output `["72" |-> 1]` was not TLA+.
- 8b51482: Release pipeline: every GitHub Action is pinned to a commit, the npm version used for publishing is fixed, and the workflow's default permission is read-only.
- 93212bf: Fix wrong results with set filters over a product, a function set, a record set or `SUBSET` whose predicate reads the state. A definition holding such a set could keep its value from an earlier state, which gave missed and false invariant violations and wrong state counts (#10, #15, #18), and such a set assigned to a variable in `Init` failed with "identifier is either undefined" (#3).
- e786297: Liveness: a disjunction of `[]<>` formulas is checked as one `[]<>` of the disjunction (and a conjunction of `<>[]` as one `<>[]`), as TLC does. Fairness written by hand as `[]<>~G \/ []<><<A>>_v` over 17 or more actions no longer fails with "The temporal formula is too large to check" (#19).
- a8167a9: An option that is not one of TLC's is now an error (`Error: unrecognized option`), as in TLC, instead of being dropped. TLC options that would change the result and are not implemented (`-continue`, `-difftrace`, `-dfid`, `-recover`, `-dumpTrace`, `-loadTrace`, `-view`, `-inv`, `-invlevel`, `-postCondition`) print a warning saying so (#4).
- eedd700: The WebAssembly fallback of the command exits with status 151 for a configuration error, as the native binary does, instead of 150.
- a4ab43a: The `tla2sany.xml.XMLExporter` stand-in writes `<level>` before `<uniquename>`, as SANY does, so readers that take the elements in document order find the levels (#5).

## 0.4.1

### Patch Changes

- 329e43f: The step cache is on by default with the compiled evaluator. It keeps, for an action instance, what the evaluation read of the state and the successors it produced, and reuses them in later states where the same things have the same values (every hit is compared in full, so results do not change). Whether it is used for a given action is measured during the run, on the time per state with and without it, so models where it does not pay run as before; on models built from many small local steps (actor-style specifications) checking takes about 10 to 20 % less CPU time and less memory. The table has a fixed size, 32 MB per worker by default (`EVERYSTATE_STEP_CACHE_MB`). `EVERYSTATE_STEP_CACHE=off` turns it off. It is off in the WebAssembly build.

## 0.4.0

### Minor Changes

- f0ebc18: Actions and invariants are now compiled once into closures over a frame of slots, with the tree-walking evaluator as the automatic fallback: about 30% less CPU on actor-style models and 6% on the benchmark set, with identical results. `EVERYSTATE_EVAL=tree` selects the tree-walker alone. An experimental bounded cache of local steps is available with `EVERYSTATE_STEP_CACHE=on` (off by default; `EVERYSTATE_STEP_CACHE_MB` sets its fixed size, default 32, per worker).
- b9a2e9d: Faster transitions: bag updates by merge, an additive content-based state fingerprint probed before a successor state is allocated, and less work per step in the evaluator; `EVERYSTATE_CACHE_STATS=1` reports how often a cache of local steps would hit.
- 4527826: `-workers N` (and `-workers auto`) runs the breadth-first search on N threads in the native binary; state counts, depth, verdict and counterexample are identical to a one-worker run.
- c375290: Add a PlusCal translator, `everystate pcal [options] File.tla` (also `java pcal.trans` through the Java stand-in, and `translatePlusCal` in the WebAssembly API), whose output is byte-identical to the Java translator's; the model checker now warns, like TLC, when an algorithm or its translation changed since it was translated.
- c912576: Remove the `everystate-java` command from the npm package.
- 416d264: Simulation mode: `-simulate [num=N]` with `-depth`, `-seed` and `-aril` generates and checks random behaviours as TLC does, for models too large to enumerate; also `check({ simulate })` in the WebAssembly API.
- 975ba5d: Trace conformance: `everystate conform -trace run.jsonl Spec.tla` (and `conform()` in the WebAssembly API) checks that a recorded run of the real system is a behaviour of the spec, and reports the first step the spec does not allow.

### Patch Changes

- 2d4202d: The WebAssembly fallback of the command now exits with the same status as the native binary (12 for an invariant violation, and so on) instead of always 0.

## 0.3.1

### Patch Changes

- f3d05fa: Add the `formal-verification` agent skill (`skills/formal-verification`), with a worked example, and ship it in the npm package.
- 8aa9fbd: Releases now go through changesets, and the crate is published from CI with trusted publishing. No change to the engine.
