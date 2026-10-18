# AWS computation optimization plan

Started 2026-10-16 on `awsoptimization`, after fast-forwarding `master` to
`categorical` at `9096a91e`. This document proposes work; it does not authorize
another instance start or a larger-knot computation.

## Objective and evidence

Minimize wall time and cost to produce durable U and V matrices and an exact,
independently replayed annihilation certificate. Make effective use of the
r8i.8xlarge's 16 physical cores, 32 vCPUs and 256 GiB RAM when the workload
benefits. CPU occupancy alone is not the objective: extra processes, repeated
arithmetic, or inflated diagrams must not count as an improvement.

The first cloud run used up to 16 workers, compact boundaries, polynomial
sharing and the frozen best-known saved presentations. All five knots passed.
See [the complete measurements](../../research/cloud_benchmark_20261016/RESULTS.md).

| Full U/V + certification + replay | Native Mac, 2 workers | AWS, 16 workers |
|---|---:|---:|
| 3_1 | 2.608 s | 21.477 s |
| 5_2 | 9.240 s | 29.183 s |

For 5_2, the evaluation collection stages took 3.859 s locally and 16.821 s
on AWS; the matrix-construction remainder took 0.635 s and 3.942 s. The
serial annihilation stage also differed: 1.586 s and 2.824 s. These are
configuration comparisons, not an isolated CPU comparison. The native and
cloud Python versions differ, worker counts differ, and these were single
full-workflow measurements rather than repeated matched trials.

The 33 Docker resource samples reached only 531.8 MiB of reported working-set
memory and approximately one core of sampled CPU use. Five-second sampling
can miss short parallel bursts. It does not establish an exact peak or prove
that a specific resource was the bottleneck.

Code inspection identifies testable causes:

- `parallel_backend.ordered_map` constructs a new fork pool for each call.
  `max_workers` uses the configured width without limiting it to item count.
- Each worker writes a private SQLite shard; the parent imports completed
  shards serially. This protects correctness but adds work at each barrier.
- `Store.connect` opens a connection, configures WAL and FULL synchronization,
  and closes it for every operation, including reads. Store initialization,
  source publication, checkpoint pieces, events and manifests add transactions.
- `compact_packed.evaluate` republishes source bindings for every input;
  `save` commits checkpoint pieces and the manifest separately. Already
  existing immutable facts may therefore still incur avoidable overhead.
- The existing per-input timer includes checkpoint work and excludes some
  setup. It is not a pure arithmetic timer.

Storage latency, pool startup, repeated initialization and serial reduction
are hypotheses to measure individually. Do not attribute the entire slowdown
to any one of them yet.

## 1. Establish a controlled baseline and instrument the boundaries

First add an opt-in profiling mode, leaving production behavior unchanged.
Record monotonic wall time and process CPU time separately for plan loading,
source registration, pool startup/shutdown, arithmetic, serialization, database
read/write/commit, shard validation/import, U/V reduction, longitude checks,
annihilation and replay. Accumulate worker CPU time as well as parent CPU time.
Record transaction and connection counts, bytes written, checkpoint counts,
process count, cgroup memory peak, CPU throttling, and disk I/O/latency evidence.
Keep diagnostics out of mathematical identities and immutable cache keys.

Run the same frozen 5_2 and 6_1 inputs through the same container/runtime and
checkpoint policy on AWS at 1, 2, 4, 8 and 16 workers. Test 32 only if the
16-worker result shows sufficient parallel work and memory headroom. Cap each
trial's actual pool size at its available independent jobs. Repeat short
cases three times, alternate trial order, and distinguish the first runtime
startup from later starts and first file access from warm access.

Use a new result store per fresh trial. Measure recovery/cache hits separately.
Capture runtime versions and source/input hashes. For Mac comparisons, record
native architecture/runtime differences; the emulated amd64 container is a
compatibility comparison, not a native CPU-speed control. Do not re-search
presentations or substitute historical polynomial/matrix results.

**Exit:** identify the dominant measured cost and the best tested worker count
for each stage. Report distributions and total certified wall time, not just
the fastest sample. No 6_2 or 8_11 computation is needed for this step.

## 2. Reduce durable-store overhead without weakening recovery

Implement in small, separately measured changes:

1. Use process-local connection ownership and explicit read/write scopes;
   never carry a writable SQLite connection across a fork. Avoid repeating
   journal configuration for every read. Close connections deterministically.
2. Register immutable sources once per store/worker session and cache verified
   read-only metadata. Invalidate session caches when a parent import changes
   the set of available facts; retain hash/conflict checking.
3. Batch source bindings and bounded groups of checkpoint pieces using
   `Store.transact`. Publish a checkpoint manifest only after every referenced
   piece is durable. Bound transaction size rather than accumulating an entire
   large frontier in memory or in one enormous transaction.
4. Batch diagnostic events at checkpoint boundaries; keep final results and
   recovery manifests durable. A diagnostic event is not a proof checkpoint.
5. Measure adaptive checkpoint spacing by elapsed compute time and estimated
   checkpoint cost, with an explicit maximum recoverable-work interval.
   Preserve interruption recovery, including for long individual layers.

Keep FULL durability as the production baseline. Do not silently obtain a
speedup by disabling synchronization, dropping checkpoints, or writing the
only recoverable copy into RAM. Compare disk service time before proposing
paid IOPS/throughput changes. Root-image cold reads and data-volume writes
must be measured separately.

**Exit:** exact outputs unchanged; conflicting facts rejected; interruptions
during piece writes and before manifest publication recover the last complete
checkpoint. The improvement must include durable publication time.

## 3. Schedule useful work and amortize worker setup

Start with job-count-aware pool sizing and a serial path for tiny batches.
Use measured costs to schedule heavy independent inputs first, but preserve
the original input order for reduction and certificate dependencies.

Then prototype a pool that lives across compatible evaluation batches. The
current implementation passes closures through fork-inherited `_FUNCTION`;
simply retaining that pool would leave workers executing stale closures.
Introduce explicit, versioned job messages and worker initialization instead.
Keep Sage coefficient parents and worker-local stores valid, and make worker
replacement and cancellation explicit. Retain private writer ownership and
bounded result buffering. Account for source/metadata caches in memory limits.

Measure serial shard import separately. Try bounded import batching or overlap
validated imports with remaining worker computation. Preserve atomic fact-set
publication and conflict rejection; do not share a writable database across
workers to remove the barrier.

U still publishes durably before V evaluation starts. Within a stage, use a
memory-aware admission controller: choose concurrency from predicted frontier,
polynomial and serialization memory, measured worker peaks, and a reserve for
the parent, filesystem and operating system. Never assume every heavy slide
can safely run beside 15 other heavy slides.

**Exit:** lower full-workflow wall time than the measured baseline; no stale
job execution, duplicate publication or orphan processes; clean interruption
and resumption at any stage.

## 4. Use additional cores inside a genuinely heavy input

Only pursue this after profiling demonstrates that independent-input
parallelism cannot occupy the machine and arithmetic dominates the remaining
time. Prototype bounded frontier partitions or packed-polynomial batches.
Measure serialization and exact merge cost before committing to a design.
Retain global polynomial sharing where beneficial: partitioning can duplicate
templates and turn apparent parallelism into more arithmetic and memory use.

For a Python-bound hot loop, compare process partitioning with an exact native
kernel that can release the GIL. Start from profiling evidence, preserve
arbitrary-size integer and Laurent-exponent behavior, and compare every
intermediate frontier against the current evaluator on small cases. Do not
assume numerical BLAS threads accelerate dictionary/integer skein arithmetic.

Treat serial matrix reduction and annihilation as separate bottlenecks.
Parallelize only independently checkable exact tasks supported by their
dependency structure. Keep the existing certificate and replay contract.

## 5. Scale validation and decide whether the machine is worthwhile

After each accepted change, repeat the frozen full 5_2 and 6_1 workflows,
including U/V reference comparison, all zero residuals and independent replay.
Add focused tests for new persistence/concurrency semantics, including forced
worker death, mid-checkpoint interruption, corruption and conflicting imports.
Keep historical stores immutable and old readers/migrations explicit.

Use an already certified 6_2 family as the next scaling check only in a
separately authorized computation. Begin with conservative concurrency, then
increase it using measured memory and I/O headroom. Reserve 8_11 for a later
decision supported by those measurements. Do not infer its feasibility from
the tiny memory footprint of these five small knots.

For each candidate record wall time to durable U, wall time to durable V,
total certified wall time, aggregate CPU seconds, memory peak, checkpoint
bytes, recovery loss bound, and cost per completed certificate. Record both
single-knot latency and throughput when multiple independent jobs are within
the authorized workload. Keep cheaper/smaller instance types as a possible
conclusion if an r8i.8xlarge remains underused.

Every cloud experiment retains a hard shutdown deadline, process-tree stop,
persistent EBS results, compact S3 timing/status receipts, final archive and
checksum, and a verified stopped-instance receipt. Retries keep the original
deadline. Reject regressions and fail unpromising experiments quickly.

## Immediate work order

1. Add the profiling boundaries and transaction/worker counters.
2. Measure the 1/2/4/8/16-worker baseline with unchanged durability.
3. Optimize the largest measured overhead: likely store/session batching or
   process setup, but let the measurements choose the order.
4. Revalidate complete certificates and stop/recovery behavior.
5. Select stage-specific concurrency; only then consider within-input
   parallelism and larger-knot scaling.

Current status: the first direct AWS optimization session is complete. See
[measurements and validation](../../research/aws_optimization_20261016/RESULTS.md).
Bounded transaction batching, scoped evaluation connections, immutable-parent
source reuse, and job-count-aware pool sizing are implemented. Profiling also
led to exact sparse meridian substitution and operator-coefficient construction.
Three-repeat comparisons show about 5.5x lower certified wall time for 5_2 and
6_1, with roughly 88% fewer sampled bytes written. A three-knot scheduler also
improves throughput across the five distinct small knots. Within-input
parallelism and larger-knot scaling remain unimplemented and unmeasured.
