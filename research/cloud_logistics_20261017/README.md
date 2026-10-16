# Cloud logistics implementation, 2026-10-17

This stage implements resource and persistence controls. It is **not** an AWS
performance measurement; no instance was started and no network transfer ran.

## Process transport

`parallel_backend.parallel` now accepts `pending_bytes` (default 64 MiB) and
`inline_result_bytes` (default 1 MiB). `ProcessMap` also accepts a working-memory
budget and estimator. Pending bytes count serialized **input payload**, not
Python object overhead, child RSS or the caller's already materialized inputs.
A single oversized input is admitted alone. Pending count uses actual pool
width, not the larger configured global width.

Large worker results are pickled into mode-0600 files inside a private temporary
directory and sent as a small path/size/hash reference. The parent verifies the
hash before loading and removes the file. These are trusted transient IPC
objects, not persistent certificate files or externally supplied pickles.
Cloud workers set `JONESREC_IPC_DIRECTORY=/results/.jonesrec-ipc` so spills
use the data volume; this transient directory is excluded from exports.
Successful mathematical checkpoint facts still reside in immutable Stores;
transport files may disappear on interruption and are reconstructed on retry.
`results()` streams; `map()` necessarily retains its returned result list.
Memory estimates govern admission only; cgroup/RSS guards remain necessary.

## Warm batches

`deployment/aws_sage/warm_batch.py --manifest SPEC --output RESULT` uses explicit
frozen input/job descriptors, one initialized Sage process per warm worker,
disjoint per-job stores, and bounded worker lifetime. It does not retain the old
fork executor's changing closure across independent jobs. Inner per-job process
budgets plus a coordinator slot count against the batch core budget. Estimated
memory includes idle resident workers; the default 384 MiB baseline is a
configurable estimate, not a guarantee for every Sage build. Reserve separate
host/master memory when choosing the batch budget.

Workers get separate process groups so cancellation covers nested children.
An interrupted batch retains completed per-job stores. A completed output binds
the manifest, input bundle, implementation hashes and runner source; rerunning
it is idempotent, while changed input/source is rejected.

Example manifest paths are from **inside** the compute container:

```json
{
  "inputs": "/work/inputs/frozen_inputs.json.gz",
  "cores": 16,
  "memory_bytes": 214748364800,
  "max_jobs": 3,
  "worker_baseline_bytes": 402653184,
  "jobs": [
    {"knot": "5_2", "directory": "/results/job52", "workers": 4, "memory_bytes": 2147483648},
    {"knot": "6_1", "directory": "/results/job61", "workers": 4, "memory_bytes": 2147483648}
  ]
}
```

These are illustrative memory reservations, not projections for larger knots.
`cloud_benchmark_job.py` accepts `batch_manifest` pointing to this staged file;
without it, the existing one-process frozen ladder remains the default.

## Export and restore

The host supervisor and `checkpoint_export.py` must be deployed together. The
source bundle includes both. The helper uploads default 8 MiB chunks, with S3
SHA-256 checksums and checksum/length verification. Existing matching chunks
are reused; conditional writes prevent overwriting an object that appears
between the existence check and upload. The winner is checksum-verified.
[AWS conditional-write semantics](https://docs.aws.amazon.com/AmazonS3/latest/userguide/conditional-writes.html). It publishes the immutable manifest **last**, under
`<configured output_key>.chunks/manifests/<sha256>.json`. Read the actual
`output_key` from the final status receipt: it now identifies that manifest,
not a gzip tar. Old tar archives are untouched.

Computation must be stopped before export. Quiescent SQLite files are
checkpointed, avoiding both an inconsistent missing-WAL backup and a second
full-size database copy. A busy database fails export. Partial remote chunks
are not a completed result; local EBS remains authoritative for retry. The
manifest can be restored with:

```sh
python3 deployment/aws_sage/restore_export.py --bucket BUCKET \
  --manifest-key RECORDED_MANIFEST_KEY --directory NEW_DIRECTORY
```

Each restored chunk and complete file is verified before atomic publication;
existing conflicting files are rejected. Hashes are streamed. The helper does
not compress chunks: it trades gzip CPU/temporary space for potential extra
network bytes, so remote throughput and cost require measurement.

Final network activity runs in a spawned process killed at the export deadline.
The supervisor always requests shutdown afterward. `export_reserve_seconds`
(default 90) is configurable, **not** an adaptive prediction of a huge export's
duration. Export still starts after the computation container stops; background
job-boundary exports remain future work. A failed export is reported as such,
not as a successful remote backup. Snapshot-based offloading is not implemented.

## Local evidence

- Transport: input byte admission, estimated memory admission, large-result
  roundtrip, corrupted-result rejection, Sage matrix/parent roundtrip, existing
  failed-worker/checkpoint recovery and nested-process tests.
- Export: committed SQLite WAL roundtrip, incomplete upload retry, manifest-last,
  chunk corruption, unsafe paths, immutable conflicts, fake S3 checksum checks,
  and bounded-process deadline termination.
- `export_memory.json`: 32 MiB source, 1 MiB chunks, about 3.3 MiB Python-tracked
  peak allocation against a local hash-verifying sink. This is not process RSS,
  a live S3 measurement, or a claim about total metadata for arbitrarily many
  files.
- Warm worker: fresh jobs reuse a PID while preserving independent stores and
  exact U/V/annihilation checks, with replay off.
- Updated process backend passes the saved-matrix algebra regression through
  6_2. No new 6_2 diagram search or U/V construction was needed.

Run `runtime_probe.py` inside the next authorized compute container to capture
actual topology, affinity, cgroup constraints/counters and runtime versions.
Live S3 permissions/checksum support, full cloud stop/restart, bandwidth tuning,
NUMA/SMT comparisons and heavy-slide resource scaling still require that run.
Historical experiment scripts under `research/aws_optimization_20261016` remain
reproducibility artifacts; new deployments should use the production supervisor.
