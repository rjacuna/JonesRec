# Large Laurent frontier checkpoint storage

Update, 2026-10-13: optional disk-backed **live** contraction and a configurable
process-tree memory guard are now available. See
[configuration and measurements](configurable_frontier_memory.md). The original
checkpoint-only change described below did not bound live frontier memory.

The selected computation remains v2. Lower state counts in the experimental
branching backend do not compensate for its slower tested runtime. For5_2,
v2 took0.518s versus4.433s for adaptive-block U contraction.

The8_11 persistence failure was a single oversized `skein_objects.payload`
row, not an exhausted disk or a failed mathematical identity. The last
completed frontier was layer60,664086 states and23859118 coefficient terms.

`twobridge/skein_checkpoints.py` now writes bounded JSON fragments:

- Piece objects contain matching keys and polynomial term fragments. Even one
  polynomial can span pieces. Every piece is at most4MiB by default.
- Index objects contain bounded lists of content-addressed child links.
  They form a hierarchy, so an arbitrarily long piece list is not stored in
  one completion row. The completion manifest is byte-checked too.
- Each piece and index is an immutable ordinary Store object/binding. All
  pieces and indexes are durable before the layer completion manifest is
  published in its own transaction. A partial write cannot advertise a
  complete checkpoint or erase an older one.
- Sorting makes retries deterministic. Readers validate hashes, counts,
  fragment shape and duplicate monomials. Loading only one piece at a time
  avoids assembling a monolithic JSON string for a new frontier.
- Historical monolithic checkpoints and early flat chunk manifests remain
  readable. Migration writes the bounded format. Existing history stays intact.

The format does not impose a new skein relation, discard states, change the
contraction order, or solve the computational memory required for the live
frontier. It removes SQLite's single-row bottleneck and the extra giant
serialized-frontier allocation. An individually gigantic coefficient beyond
one configured chunk is explicitly rejected rather than silently truncated.
Ordinary Store payloads outside this frontier path are unchanged.

Verification:

```sh
PYTHONPATH=twobridge python3 -m unittest test_skein_checkpoints test_skein_store -v
PYTHONPATH=twobridge sage -python twobridge/test_u_checkpoint_sqlite_limit.py
PYTHONPATH=twobridge sage -python twobridge/test_u_optimization.py
```

The size-limit tests configure SQLite's actual `SQLITE_LIMIT_LENGTH` to8KiB,
reproduce its DataError, and then complete the full symbolic5_1 Laurent
calculation with bounded checkpoints. Cases include a polynomial split across
many pieces, hierarchical metadata, exact guard/resume, legacy checkpoint
resume, injected partial-write failure, idempotent retry, immutability,
missing/duplicate chunks, count mismatch, and merge into another store.
This exercises the production failure mechanism without a1GiB fixture.

Logs are retained under out/test_skein_checkpoints_final.log,
out/test_u_checkpoint_sqlite_limit_final.log and
out/test_u_chunked_regression_final.log. Runtime state guards remain in force;
checkpoint capacity is not a guarantee that8_11 can finish with available RAM.
