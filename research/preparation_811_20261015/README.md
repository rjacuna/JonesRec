# Recoverable shared preparation for 8 11

The preparation evaluator uses exact integer Laurent polynomials and shares identical frontier polynomials before expansion. The family runner covers the 52 left and right slides at core powers 0 through 25. It uses the previously selected marked graphs, reversed orders for positive powers, and the improved orders for power zero. Every selected graph is checked by replaying its recorded marked Reidemeister moves.

## Run and recover

```sh
/usr/local/bin/sage -python research/preparation_811_20261015/run.py
/usr/local/bin/sage -python research/preparation_811_20261015/status.py
```

Rerun the same command after interruption. Completed polynomials are reused, and unfinished evaluations resume from their latest committed frontier. The default store is `out/preparation_811_20261015.sqlite`; it is separate from production databases. `--store` selects another store. `--checkpoint-interval` controls the maximum number of completed layers between checkpoints. `--power` selects both slides at one power for diagnosis.

The initial limits are two million frontier monomial slots and 75 million arithmetic updates. Crossing a limit doubles it and emits an append-only event. Exhausting these limits does not discard a slide or restart its prefix. These counters are not estimates of resident memory: polynomial interning, templates, Python allocation, and checkpoint serialization also use memory. A process killed for memory pressure can recover committed work but needs a different execution strategy if the next layer still exceeds available memory.

## Immutable evidence

The task identity hashes the full marked input, its crossing order, the kernel schema, and every Python source file under `twobridge`. Exact source texts are saved in the immutable store. Changed sources or inputs create a different identity. Source changes during a calculation prevent publication of its result.

Frontiers use the existing bounded, content-addressed checkpoint chunks. A separate immutable commit binds the frontier digest, operation counters, trace, and current adaptive limits. A partially saved frontier without this commit is not resumed. The result is published only after the final closed-boundary and source checks. Existing results cannot be overwritten with different contents. Attempt events are separate from mathematical results.

`status.py` reads the store without modifying it and checks result content hashes. `--export PATH` writes an immutable compressed result snapshot; a conflicting existing path is rejected. The store itself retains frontier checkpoints and exact source snapshots. Neither command builds matrices or starts annihilation.

## Why sharing is exact

For a source connectivity state with polynomial P, each smoothing contributes a shifted loop-factor multiple of P to a target connectivity state. Equal P values can be interned even when their source connectivity differs. Grouping contributions by the triple (target connectivity, interned polynomial, monomial shift) adds their integer factors first. Distributivity gives the same target polynomial as applying each contribution separately, including exact cancellations. Different target connectivities are never combined. The specialization merging the two meridian variables is the same specialization as the existing version 3 engine.

The operation count includes both template additions and coefficient applications, plus both final factor products. It does not count hashing, sorting, allocation, checkpoint writes, or integer bit complexity. Reduced counts do not by themselves certify a runtime speedup or a minimum over all presentations.

## Verification

```sh
/usr/local/bin/sage -python -m unittest discover -s twobridge -p test_prepare_shared.py -v
```

The tests compare all 20 previously certified 5_2 polynomials and shared operation counts. They also simulate interruption, resume the exact frontier, exercise adaptive caps, reject conflicting immutable writes and corrupt checkpoints, and reject an inconsistent source identity. The 8_11 power-zero results are checked against their previously verified exact outputs on every run.
