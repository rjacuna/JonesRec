# Configurable memory guard and disk frontier

Current preference for this machine: keep the fast in-memory evaluator and
use the [external watchdog with automatic resume](external_memory_watchdog.md).
The disk-mode examples below remain opt-in, not the local default.

Implemented 2026-10-13. This changes how the Laurent contraction is stored and
scheduled; it does not change its state space, crossing order, coefficients,
or certification criteria. The existing in-memory mode remains the default.

## Use

For example, on this 24 GiB machine, an optional 12 GiB computation budget
leaves substantial headroom. This is a starting configuration, not a proven
safe budget for every workload or for other applications running alongside it:

```sh
PYTHONPATH=twobridge sage -python twobridge/certify_knot.sage \
  --knot 4_1 --route longitude --rebuild-longitude \
  --db out/guarded_longitude.sqlite --workers 1 \
  --frontier-storage disk --frontier-chunk-terms 4096 \
  --frontier-cache-mib 32 --memory-limit-gib 12
```

The same resource flags are available on `run_u_versioned.py`,
`u_laurent_engine.py` and `automate_stored_annihilation.py`. Disk storage applies
to the v2 Laurent evaluator and the merged/unmerged v3 longitude evaluator.
Other engines, including the generic relative-fusion route, only receive the
process-tree memory guard; they have not been converted to disk contraction.

| Option | Default | Meaning |
|---|---|---|
| `--frontier-storage memory\|disk` | `memory` | Use an in-memory frontier or stream terms through SQLite. |
| `--frontier-chunk-terms N` | 4096 | Maximum input terms in one disk transaction, including fragments of a single polynomial. |
| `--frontier-cache-mib N` | 32 | SQLite page cache per active disk frontier; mmap is disabled and temporary sorts use files. |
| `--frontier-directory PATH` | `disk-frontiers/` beside the facts DB | Workspace location, independent of immutable checkpoint storage. |
| `--memory-limit-gib N` | disabled | Sum of current RSS of the coordinator and its descendants. |
| `--memory-poll-seconds N` | 0.25 | Watchdog sampling interval. |

Programmatic use:

```python
from computation_resources import resources
with resources(frontier_storage='disk', frontier_chunk_terms=4096,
               frontier_cache_mib=32, memory_limit_gib=12):
    answer, stats = evaluate(spec, store, task)
```

Settings are inherited by fork workers. A single watchdog monitors their total
RSS; the budget is not multiplied by the number of workers. Summed RSS counts
shared pages more than once, so it is conservative. Disk contraction processes
one batch at a time within each kernel; `frontier` process parallelism is
bypassed in that mode. Independent columns/slides/primes may still run in
parallel under the common memory guard.

## Exactness and resume

A crossing transition is linear in the input coefficients. Partitioning its
terms into chunks gives `T(sum chunks) = sum T(chunk)`. Contributions with the
same connectivity and Laurent monomial are added exactly, including
cancellations between chunks. Coefficients are stored as decimal text and
added with Python arbitrary-precision integers; SQLite floating-point sums or
64-bit coefficient arithmetic are never used. Modular reductions commute with
these additions and multiplications.

Both the input and accumulating output frontier reside in SQLite. The input
cursor and all contributions from a batch commit together. An interrupt or
process death therefore retains the previous complete batch; rerunning the
same task resumes without adding any batch twice. A failed import is never
marked complete. A workspace lock prevents simultaneous writers to one task.

Complete frontiers are also streamed into the existing content-addressed
checkpoint format, with bounded index construction and publication of the
manifest last. The manifest uses a separate `laurent_disk_frontier` binding
because its serialization order may differ from in-memory checkpoints. Both
evaluators can load either kind. Partial checkpoint writes cannot advertise
completion. The mutable workspace remains a trusted computation cache,
separate from the immutable published facts.

Memory limits, batch size and cache size do not enter mathematical task or
result identities. They can be changed on restart. Keep the same workspace
directory to retain progress inside a layer; moving only the facts database
allows restart from its latest complete checkpoint. Old source-bound task IDs
are not silently relabeled by this code change. Existing explicit migration
requirements still apply. Pre-change sources were preserved under
`out/skein_sources/before-memory-chunking-16b462ce469b7a54/`.

The parent-store read connections are now explicitly closed as well. SQLite's
connection context manager alone commits/rolls back without closing them.

## Measurements and limits

Separate processes, 512-term batches, 1 MiB SQLite cache:

| Case | In-memory peak RSS | Disk peak RSS | In-memory time | Disk time |
|---|---:|---:|---:|---:|
| Synthetic, 50,000 input terms | 48.4 MiB | 27.1 MiB | 0.018 s | 0.376 s |
| Synthetic, 200,000 input terms | 121.4 MiB | 27.0 MiB | 0.076 s | 1.492 s |
| 4_1 U with one core, 23 layers | 242.7 MiB | 241.6 MiB | 0.016 s | 0.058 s |

The synthetic experiment streams a single large polynomial, including
overlapping output monomials, and checks the exact output count and coefficient
sum. The 4_1 outputs have the same full coefficient hash. RSS includes each
interpreter's startup; the small knot is dominated by Sage's baseline memory.
These are single-run observations, not general speed estimates. Raw receipts
and the reproducible driver are `disk_frontier_memory_20261013.json` and
`twobridge/benchmark_disk_frontier.py`.

This establishes bounded frontier buffering in the tested implementation.
It does not establish that 6_2 finishes on this machine. No 6_2 or larger knot
was launched. Disk mode costs I/O and can be slower when the frontier already
fits in RAM. The workspace needs room for two frontiers, a transaction journal,
and saved checkpoints; SQLite retains allocated pages for reuse.

The memory watchdog runs in a separate interpreter, sends an interrupt on
limit breach, and forces termination after three seconds if the computation
does not unwind. Committed SQLite batches survive either path. It is a sampled
guard, not an OS-enforced allocation ceiling: a single allocation can overshoot
between samples, so headroom is necessary. It does not guarantee immunity to
OOM. Final polynomials, Sage conversion, matrix reduction and later algebra
still use RAM; the watchdog covers them, but disk frontier mode does not make
those phases out-of-core. If they exceed the budget, the computation stops
rather than establishing completion.

## Verification

- Exact 4_1 comparisons for v2, merged v3 and unmerged v3, over integers and
  modulo 101; changing batch/cache settings preserves exact result records.
- Existing checkpoint import, disk-to-memory resume, partial-layer resume,
  parallel-column execution and worker-store import.
- Arbitrary-size coefficients, cancellation across batches, a polynomial
  larger than its chunk limit, multi-level checkpoint indices, incomplete
  import/write rejection, identity mismatch and hard-process-exit recovery.
- Actual child-memory limit breach and forced termination when an interrupt
  is ignored.
- Full trefoil longitude construction and stored-A certification through the
  CLI with disk mode, two workers and a 2 GiB process-tree limit, followed by
  successful independent algebraic replay of the exported certificate.

The listed suites passed 27 standard-library tests, three Sage integration
tests and two existing longitude regression tests. Logs, including the full
trefoil certification and replay, are retained in `out/memory_chunking_20261013/`.

Commands:

```sh
PYTHONPATH=twobridge python3 -m unittest test_disk_frontier \
  test_computation_resources test_skein_store test_parallel_backend test_skein_checkpoints
PYTHONPATH=twobridge sage -python -m unittest test_disk_laurent
PYTHONPATH=twobridge sage -python twobridge/test_longitude_upgrade.sage \
  Upgrade.test_quotient_resume_migration_and_parallel Upgrade.test_interrupt_running_pool
```
