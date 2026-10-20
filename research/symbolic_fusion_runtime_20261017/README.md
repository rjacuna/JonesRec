# Recoverable symbolic fusion runtime

This replaces the **experimental runner**, not the mathematical fusion rules.
The original 6_3 experiment and its checkpoint remain unchanged and stopped.
No AWS operation or 6_3 continuation is part of the validation runs. The user subsequently authorized a local 6_3 restart after validation; its launch receipt will be recorded separately.

## Correctness and recovery

* Store coefficients as explicit sparse polynomial numerator/denominator terms.
  Restoring trusted, hashed pairs uses no expression evaluation or repeated GCD.
* Stream bounded gzip chunks; intern identical coefficients within each chunk.
  Read back hashes, bind metadata with a manifest digest, publish the head last,
  and only then remove unreachable old chunks. The current frontier is retained.
* A coordinator lock prevents competing writers. Result reuse validates the
  source/input identity and data checksum. Interrupted result publication can
  be completed if the recomputed immutable bytes agree.
* Pin executed repository dependencies and runtime versions; save the exact
  source files in each run's `source/` directory. Do not modify them in place.
* A legacy importer verifies the original source/data digests and requires the
  target diagram, rank, framing and event plan to agree. It parses only expanded
  polynomial arithmetic, not arbitrary Python or Sage expressions. The original
  archive stays intact. Legacy external dependencies were not pinned; the
  migration metadata records that limitation rather than inventing provenance.
* Save final events as complete in the same transaction. A stop request saves
  the last complete frontier. Parallel partial events are not complete frontiers;
  their committed chunks are optional resumable acceleration.
* Publish U's matrix before reducing/publishing V. Exact matching raw V prefixes may already be captured while computing U.
  No Hhat, annihilation computation or independent replay is started here.

## Resource and performance options

Default arithmetic remains serial and exact. Options permit denominator-cleared
per-destination sums, destination-owned or source-owned parallel events, a
bounded shared process pool for recoupling groups, and independent tangle halves.
No nested pools are created. Task caches are bounded and recomputable. A parent
stop is forwarded to workers; a grace period ends with worker termination while
preserving the previous complete frontier. Current process-tree/cgroup memory
controls pressure; platform-normalized peak RSS is reporting only.

`--half-first` recouples each half before constructing the other, if halves are
not being built concurrently. Its memory/time benefit must be measured.
`planner.py` screens geometry-preserving Morse directions by bounded support
propagation. It labels truncated searches and does not claim a global minimum,
exact cancellation count, or automatic transfer of a planar contraction order.

On x8aedz, local NVMe may hold task caches and temporary exports; durable heads,
chunks and results need persistent EBS or a verified S3 export before stopping.
The existing `deployment/aws_sage/checkpoint_export.py` can export this directory
as ordinary files with writers stopped. No cloud backup is claimed by local
completion. `column_policy.py` now scales the 232-GiB profile with the actual
container limit instead of imposing its old thresholds on larger machines.

## Validation

`test_runtime.py` checks exact codecs, corruption, metadata, interrupted
publication, locking, legacy design mismatches, stopping/restarting, and exact
forward/reverse event kernels. `validate_workflows.py` runs 5_2, then 6_1, then
6_2, comparing all generated polynomials and both matrices to saved references.
Each variant uses a fresh process and fresh computation store. Saved slide
relations are shared inputs. No historical baseline is rerun.

Timings include fresh process startup, preparation and exact verification.
Process peak RSS is not aggregate parallel memory; the controller separately
samples summed process RSS (which can double-count shared pages). Unique memory
is unavailable on this macOS host and is reported as null, not zero. A 180-second
per-process budget rejects slow variants without running forever.

Use `sage -python optimized.py --help` for the preferred profile: exact prefix reuse, no disk task cache, serial contractions and warm recoupling workers. Small knots stay serial. `run.py` remains the explicit experimental interface. Neither starts Hhat, annihilation, or AWS.
The source tree is pinned at launch: changes require a new run identity.
