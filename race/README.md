# everystate race

Finds race conditions between the writers of a Postgres row, proves their absence, and hands back a deterministic reproduction. It runs real code against real Postgres. Nobody writes a model by hand.

```
node race.mjs                 # every training fixture
node race.mjs <fixture-name>  # one fixture, train or held-out
node eval.mjs                 # judge, training set
SET=heldout node eval.mjs     # judge, held-out set
node stress.mjs 40 6          # brute-force ground truth (40 jittered runs per fixture)
```

## How it works

1. **Record.** Each writer is plain async code that calls `db.query` and announces outside-world side effects with `effect('refund')`. The harness gives every process its own connection and parks it before each statement. That way any interleaving can be driven exactly. Lock waits are detected via `pg_stat_activity`.
2. **Learn.** Each statement is classified as BEGIN at an isolation level, a guarded or unguarded UPDATE, SELECT [FOR UPDATE], a unique INSERT [ON CONFLICT], or COMMIT/ROLLBACK. Together with Postgres's answer, these build a program tree for each writer. The code itself is never parsed.
3. **Model.** `lib/model.mjs` generates TLA+ that composes the learned trees with PostgreSQL 18 semantics:
   - row locks held to the end of the transaction;
   - READ COMMITTED re-checking the latest version;
   - RR/SERIALIZABLE snapshots with first-updater-wins `40001`;
   - autocommit `FOR UPDATE` releasing its lock immediately;
   - unique inserts waiting on uncommitted conflicts.
4. **Check.** everystate explores every interleaving. It has three properties: `Explored`, `OnlyLegalTransitions`, and `EffectsAtMostOnce`.
5. **Refine or confirm.**
   - If the model reaches a Postgres answer no real run has produced, that schedule is replayed on real Postgres and the tree grows.
   - If a promise breaks in the model, the schedule is replayed on real Postgres. It is reported as a race only if the real outcome is bad too. Otherwise the real run corrects the model.
   - If everything holds, every interleaving of the learned programs keeps the promises.

Output for a race is the story in the code's own terms, plus `out/<fixture>/repro.mjs`, which replays the exact interleaving and exits 1 while the bug exists:

```
cancel   reads status -> pending
pay      UPDATE status = 'paid' WHERE status IN (pending) -> 1 row
cancel   UPDATE status = 'cancelled' (no status guard) -> 1 row
BROKEN: illegal transition paid -> cancelled
```

## Results (Postgres 18.6, 4 cores)

| Set | Score | Races found and re-confirmed on real Postgres | False alarms | Safe fixtures proved | Total time |
|---|---|---|---|---|---|
| train (16) | 16/16 | 8/8 | 0 | 8/8 | 3.6 s |
| held-out (10) | 10/10 | 5/5 | 0 | 5/5 | 3.3 s |

- **Held-out set.** It was written by a separate agent that never saw this tool, and was evaluated once.
- **Labels.** They were cross-checked by stress testing: every bug fixture broke in at least 14 of 30–40 jittered runs, and every safe fixture broke in none. The one exception was a train fixture whose label was wrong and fixed before any tool run (`webhook-dedup-autocommit`).
- **Versus stress testing.** Stress testing found these bugs too. What race adds is a *proof* for the safe fixtures, which stress testing can never give, plus an exact, replayable interleaving instead of "fails sometimes". It needs 2–8 real runs per fixture.

## Limits

- One row and one status column.
- Only the statement shapes above. Anything else makes the verdict `unsupported` and names the statement.
- At most 3 processes.
- The proof covers the code paths learned from real runs. `Explored` makes the checker report any path the model can reach that no real run has taken.
- The model checks the `40001` on `UPDATE`/`FOR UPDATE`, but not SSI's read/write dependency aborts under SERIALIZABLE for transactions that only read.
