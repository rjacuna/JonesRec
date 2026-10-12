# Exact process backend and immutable fact transactions

The backend supports independent U core columns, left/right slide families,
Laurent frontier state batches, moment interpolation nodes, pivotal forward/
backward halves, interpolation outputs, symbolic CRT primes, rational
reconstruction coefficients, Ore product coefficients, Ore subtraction
coordinates, semilinear orbit coordinates, and exact product/dependence checks.

Dependent crossing layers, descending Ore steps, orbit rows, and final
certificate stages retain barriers. The completed U degree determines the
slide range. Nested work executes locally inside each worker, so `--workers`
is a process budget rather than a multiplier at every nested stage.

## Usage

The promoted U runner and automatic certificate driver accept `--workers N`,
`--parallel-stages STAGE ...`, and `--db PATH`. With no selected stages all
supported stages are enabled; the default worker count remains one. Individual
stages can be selected to measure or avoid process overhead on small tasks.

```sh
PYTHONPATH=twobridge /usr/local/bin/sage -python twobridge/run_u_versioned.py \
  --knot 5_2 --presentation 7 5 --braid 1 1 1 2 -1 2 \
  --benchmark aj/data/U_versions_benchmark_33a9abfb3aa64e0b.json \
  --stage trace --backend laurent --certify --workers 2 \
  --db out/parallel_52_cert.sqlite --verbose
```

Stage names: `columns`, `slides`, `frontier`, `moments`, `bilinear`,
`interpolation`, `primes`, `reconstruction`, `ore-products`, `ore-updates`,
`exact-checks`. The library API is `parallel_backend.parallel(workers, stages)`.
The standalone 8_11 race also accepts the worker and stage flags. No existing
8_11 job was stopped or replaced for this work, and no 6_3 work was launched.

## Persistence model

The Datomic-inspired model distinguishes immutable assertions from execution
observations. `Store.transact` hashes a canonical, sorted set of assertions
`(task, kind, slot, object_hash)`. Replaying or reordering that transaction is
idempotent. A conflicting assertion aborts the entire transaction. Changing a
result requires a new input/version/task identity; it cannot replace history.

New bindings and observations use the legacy SQL `created` column only as a
zero compatibility placeholder. Neither transaction identity, mathematical
cache identity nor event ordering depends on wall-clock timestamps. Local event
sequence numbers preserve repeated attempt observations. Timing durations are
observations, never mathematical result fields. Historical rows are retained.

Each process writes private per-job SQLite shards. Inherited stores are routed
again for every job, even when a process is reused. Parent data is read-only;
workers need not copy the full database. `--db` redirects legacy default paths
consistently, including modules that imported the constant before the override.
Other explicitly supplied stores retain their own paths.

Shard union verifies hashes and conflicts and imports objects, bindings,
transaction records, and observations in one SQL transaction. Readers cannot
see a completion manifest before its pieces. Failed imports publish no new
facts. Repeated imports preserve a single copy of every fact/event origin.
Frontier chunking and old checkpoint decoding remain supported. A worker
exception retains written checkpoints; a later invocation resumes the same
content-addressed task. Process death fails the map rather than hanging an
unrecoverable pool. Partly written shards survive for replay.

CRT reductions consume a deterministic prime plan regardless of completion
order. Rational reconstruction retains separate denominator-profile cohorts;
all candidates still require exact characteristic-zero checks, including
nonzero remainders. Accepted known-divisor results contain deterministic
mathematics; alternative prime evidence has its own immutable assertions.
The 8_11 exact verifier now checks denominator-cleared coefficients directly
instead of first building the full rational Ore product.

## Scheduling and limits

This is a bounded local computation backend with synchronous mathematical
barriers, not a distributed job service. Forked Sage processes preserve the
coefficient parents and avoid sharing mutable Sage globals between threads.
It currently requires a fork-capable host. Pending submissions are bounded;
frontier batch results stream into an exact reduction before the next layer.
There is no global distributed lease service or automatic RAM-based admission
controller. Worker counts must fit the host's memory. A contraction's state
count is unchanged by parallel execution.

Progress inspection includes native and imported events and live shard events,
deduplicated by origin and local sequence. It remains read-only.

The broad numerical implementation manifest intentionally changes with this
release. Historical task/source snapshots remain available; cached frontiers
are never relabeled as produced by new source.

## Measured 5_2 results

Fresh Sage processes, cold timings including worker startup (seconds):

| Work | 1 worker | 2 workers | 4 workers |
|---|---:|---:|---:|
| Full U and independent slides, including compilation | 2.037 | 1.462 | 1.304 |
| Same work with fresh immutable checkpoint storage | 2.849 | 2.279 | 2.103 |
| Symbolic-parameter integer CRT, largest required core power | 2.838 | 1.586 | 1.097 |
| Complete moment-node reconstruction for U colors 0–3 | 17.426 | 11.357 | 8.013 |
| Frontier batching, largest required core power | 0.458 | 0.599 | 0.560 |

All exact output hashes agree across worker counts. Warm results are recorded
separately: moment caches help sequential execution more than independent
fresh worker pools, and the two-worker warm moment run was slower. Tiny Ore
operations/known-divisor examples also lose to process startup at this size.
These paths remain selectable; the implementation does not claim every
parallel slice is a speed improvement.

The timings do not include the separate final stored-A proof. The CRT division
microbenchmark uses an actual stored 5_2 A with a constructed known left
multiple and nonzero remainder as an arithmetic oracle; it is not itself an
annihilation proof. The end-to-end run separately constructs its operator from
the geometric U trace, certifies H using an order-14 multiplier, transports
through Habiro, and certifies stored A using an order-2 residual multiplier.
Its independent replay recomputes the trace initials and exact identities and
rejects a corrupted H multiplier. Geometric identification remains the same
explicit input assumption as before; this is not a new Lean proof.

Receipts:

- `parallel_52_isolated_9ec078f0eff666a2.json`: isolated cold/warm speed and exactness,
  with and without persistence, per-process memory high-water marks.
- `parallel_52_benchmark_93341d3d180b0cee.json`: exact Ore/division/Wang regressions
  and additional sequential/parallel comparisons.
- `parallel_backend_validation.json`: final source hashes, logs, certificate
  and independent-replay references.

The isolated benchmark source snapshot predates only a progress-reader filter
fix and its unit test; numerical source files are unchanged. The final
validation records both versions explicitly. Memory records are per-process
high-water marks, not an aggregate simultaneous RAM measurement. The existing
8_11 CRT worker continued in the background during these local measurements.
