# everystate

## 0.4.6

### Patch Changes

- afd0b10: Two operators with nothing to say which binds tighter are a parse error, as in every version of TLC: `a \cup b \cap c`, `A /\ B \/ C` written on one line, `a = b = c`, `[]x'`. everystate accepted these and grouped them left to right; now it reports TLC's "Precedence conflict", so write the parentheses. The message names the operators as SANY does (`\union`, `\leq`, `-.`). The README says which TLC everystate follows.
- 47446a9: A safety check uses much less memory: a state is no longer kept once it has been expanded. A counterexample's states are found again by taking its steps (the same states as before, in every setting and with workers). Peak memory on models whose states are large: MCLamportMutex 605 MB to 121 MB with one worker and 246 MB to 140 MB with four, PlusCal's Detlefs 1004 MB to 142 MB and 618 MB to 215 MB, a 14-million-state Philosophers 1087 MB to 732 MB; run time is unchanged. States are still all kept with temporal properties, `-dump`, a state store, and when the specification prints, sets a TLC register, reads a file or chooses at random, since taking a step again would repeat that.
- 894fd5a: The binary inside the archives attached to a GitHub release is executable. (It was packed with mode 644, so a tool installing from the archive got a file it could not run; the npm package and the Homebrew formula were not affected.)

## 0.4.5

### Patch Changes

- 0adb04e: A filtered set over a product, `SUBSET` or function set whose predicate reads the state through a LET name, an operator argument or the substitution of an instance was taken for a constant and kept the value of the first state it was made in: false invariant violations, missed states, or an "identifier is undefined" error where TLC passes. The level of such delayed bindings is now counted when the set is made, and a zero-argument definition is cached only when its level is constant, as in TLC.
- 1a4bad0: `IsFiniteSet` and `Cardinality` of `kSubset(k, S)` over a finite `S` too large to enumerate give TLC's answers instead of FALSE and an error, and `SUBSET A = SUBSET B` is decided from the bases. In a postcondition after a run without a violation, `TLCExt!CounterExample` is the empty graph `[action |-> {}, state |-> {}]`, and `TLCExt!ToTrace` turns a counterexample's states into a sequence.
- 0adb04e: A set of records, a Cartesian product or a set of functions with more than 50 million elements is reported as an error before any of it is built, instead of the process running out of memory, and one with an empty component is empty at once. An error while an `ASSUME` is evaluated ends with exit status 10, and a false postcondition with 10 in every mode, as in TLC.
- 1a4bad0: `IOUtils!IOSerialize` and `IODeserialize` accept `TRUE` for compression: gzip files, such as the trace files TLC writes, are read, and written in a form TLC and gzip read. No new dependency.
- 1a4bad0: The SVG module's `SVGElemToString`, `NodeOfRingNetwork` and `PointOnLine` are implemented as TLC's Java overrides are (they returned placeholder values), and `TLCGet("level")` in an `ALIAS` is the position of the state in the trace, so an animation spec writes one frame per state: the Tower of Hanoi animation writes the same eight SVG files as TLC. `NodesOfDirectedMultiGraph` and `GraphViz!DotDiGraph` are still not implemented.
- 0adb04e: `everystate java ... tla2sany.SANY` prints the parse or semantic error of a module instead of exiting silently, and checks every file it is given, stopping at the first with an error.
- 0adb04e: An initial state is checked as soon as it is found, as in TLC, instead of after all of them have been collected: a violation in an early initial state is reported even when a later one cannot be computed or the set of initial states does not fit in memory, and an invariant that reads what `Init` set with `TLCSet` sees the value for its own state. With `-workers N` the initial states are still collected first when nothing in `Init` or the checks can have an effect.
- 0adb04e: A configuration override scoped to a standard module (`Nat <- [Naturals]Def`) is accepted when the specification reaches that module only through another one, such as Naturals through Integers, as in TLC.
- 0adb04e: `TLCExt!TLCDefer(expr)` no longer evaluates `expr` for every candidate successor: simulation runs the expression last deferred for the successor it chooses, once per step, and breadth-first search runs none, as in TLC. `TLCExt!TLCFP(v)` is a 32-bit fingerprint of the value instead of 0 (equal values give equal numbers; they are not TLC's numbers, which depend on its randomly chosen polynomial).
- 0adb04e: The variables of a state are printed in TLC's order also when two of them fall into the same bucket of SANY's symbol table: the order then follows how that table was filled and grown, not the order of declaration.
- 1a4bad0: `everystate java -version` (and `--version`) prints a version line and exits 0, as tools that probe for Java expect, instead of failing with "unsupported main class".
- 1a4bad0: The options `-noTE`, `-noTEBin` (in any letter case) and `-noGenerateSpecTEBin` are accepted, as in TLC.
- da85581: A state store: the states a check finds can be kept in a SQLite database instead of memory, with the same result. Native: `-store sqlite:FILE`, in a build with the cargo feature `sqlite` (`cargo build --release --features sqlite`; the prebuilt binaries do not have it). From JavaScript: `check({ ..., store })`, where `store` is anything with a synchronous `exec(query, ...bindings)`, such as a Durable Object's `ctx.storage.sql`. With a store, memory holds 50 to 70 bytes per state (fingerprints and a few numbers) instead of the states. It pays where states are large and mostly different; where the search on value ids already keeps states small, a store saves little and the check runs several times slower, because it runs on one worker, on values and without the step cache. The default, everything in memory, is unchanged. The database is the working storage of one run: a check cannot be continued from it, and the fingerprint set stays in memory. The package also exports `everystate/everystate.wasm`.

## 0.4.4

### Patch Changes

- d1e6c48: The search works on value ids. Values are hash-consed and the step cache is keyed on their ids; an action's top runs on a state's ids, and on a cache hit a successor's fingerprint is computed from its parent's and the stored changes before the successor is built, so a successor that is a known state costs integer work only. On actor-style models one worker takes about 4x less CPU and a quarter of the memory (the five larger Feynman models: 5.27 s to 1.35 s), and 8 workers about 3x less wall time (1.42 s to 0.45 s): with `-workers N` the workers expand levels on ids and decide which states are new themselves, in the order of a one-worker run. Results are unchanged. Where the step cache does not pay, models run as before, up to 4 % slower. With `-workers N` the workers start with the search and take levels from 512 states, so with 8 workers a model of under about 25,000 states runs no faster than with one, and takes several times its CPU and up to 80 MB more memory.

## 0.4.3

### Patch Changes

- 7b23da8: Labels and subexpression selectors (TLA+ version 2) are supported: `lab:: expr`, `lab(x):: expr`, `Op!lab(x)`, `Op!2`, `Op!<<`, `Op!>>`, `Op!@`, `Op!:`, `Op!(x)`, also through instances. They are resolved when the specification is loaded and cost nothing during the search. TLC's `suite/test206`, `test209`, `test219` and `test219a` now give TLC's result.
- c70f5f8: Temporal properties are now also checked during the search, as TLC does by default, so a liveness violation near the initial states of a large model stops the run in seconds instead of after the whole state graph is built. `-lncheck final` keeps the check at the end only and `-lncheck off` skips it, as in TLC; the checks happen at fixed state counts (65536 expanded states, then every fourfold growth), so results do not depend on timing or on `-workers`.
- d331f76: Action properties and action constraints: a value computed from the next state (such as an argument `x'` passed down a chain of definitions) is now computed once per step instead of at every use. A property that took 42 s on a two-state model now takes 0.02 s (#31).
- dfa664c: Remove two environment variables that were left from experiments: `EVERYSTATE_ENGINE=classic` and `EVERYSTATE_CACHE_STATS`. Results and speed are unchanged.
- 98cbf2b: A temporal property whose counterexample is a finite behaviour, such as `[](P => []Q)` in a specification without fairness, is now reported during the search, when the state that completes the counterexample is expanded, as TLC does: the trace ends in that state and the exit status is 12. Before, such a violation was found only when the state graph was checked, which never happened in a model with an unbounded state space.
- 9770056: The error trace and the edges of `-dump dot,actionlabels` now name a step the same way. The `everystate` command follows current TLC in both (`Run(TRUE)`); the `everystate java` stand-in, which presents itself as TLC 2.19, follows that release in both (`Run`) (#8).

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
