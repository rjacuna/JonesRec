# Cloud logistics and scaling audit for r8i

Date: 2026-10-17. No AWS instance was started. This revises the earlier audit's emphasis: that report considered persistence and worker behavior, but did **not sufficiently separate portable algorithmic improvements from reasons to rent this particular machine**. A faster fraction-free algorithm could help both machines. The cloud case must instead be justified by amortized setup, sustained throughput, memory capacity, or measured hardware-specific dispatch.

## What is actually timed

There are three distinct elapsed times:

1. **Recorded computation:** `run_family.total_attempt_seconds`, starting after source hashing/input export, Store initialization, module loading and plan lookup. It includes diagram tasks and their pool lifetimes, matrix reduction/publication, algebra, and historically replay. We already subtracted each trial's replay; do not rerun just to obtain that baseline.
2. **Container job interval:** starts before `docker run`, ends when the host notices exit. It also includes interpreter/import/setup/validation outside the inner timer, profiling setup/teardown, and the supervisor's one-second polling quantization. It excludes the subsequent per-job S3 status request.
3. **Session elapsed/billable lifecycle:** VM request/boot/readiness/SSM, queue staging, jobs, intermediate control-plane work, final compression/archive/upload and shutdown. Not every elapsed second before the instance enters `running` is billable. The recorded 29-minute research session contained interactive experiments and must not be treated as necessary production runtime.

`cloud_overhead_derivation.json` records the arithmetic from existing receipts:

| Saved case | Inner median including replay | Median outer-minus-inner gap |
|---|---:|---:|
| 5_2 | 5.331 s | 1.753 s |
| 6_1 | 8.961 s | 2.114 s |

The second column's replay is already removed in `replay_adjusted_baseline.json`: 3.803 and 5.891 seconds. The outer-minus-inner gap is **not pure Docker latency**. A separate local orchestration took 38.862 seconds for six runs whose recorded computation totals summed to 25.053 seconds; local runs also have substantial excluded startup. The local summary does not preserve individual wall times, so this is not an equal-stage startup comparison.

The saved EC2 start-request-to-host-supervisor interval was **44.272 seconds**. It combines launch readiness and orchestration; the evidence does not split boot from SSM or request handling. The final 750,094,434-byte archive uploaded successfully, but its compression/transfer duration was not separately retained in the compact receipt. Do not invent a number for it.

Crucially, the reported 1.64x/1.68x computation ratios already exclude boot, Docker/import setup outside the inner timer and final S3 export. Those omitted costs cannot explain those ratios.

## The user's amortization hypothesis is right, within limits

Model one cloud session as:

`T_cloud = F_boot + sum_j [F_job + F_pool(j) + useful_compute(j) + C_checkpoint(j)] + F_export + stop`.

Each term has a different scaling law:

| Cost | Scaling behavior | What we should do |
|---|---|---|
| VM boot/readiness, source/image staging | Once per session | Reuse the existing private AMI, baked image and attached EBS. Do not rebuild/download Sage per job |
| Sage imports, source hashing, per-job harness setup | Once per fresh process | Use bounded warm job workers for a batch, with fresh per-job stores/identities |
| Pool creation and small IPC messages | Per map/batch | Make tasks coarse enough to dominate it; safely reuse initialized workers when input identity is explicit |
| Serialized matrix/frontier payload | Scales with representation size | Return verified shard references where possible; byte-bound in-flight work |
| Durable commit latency | Per commit | Keep existing batching; coalesce noncritical progress records without weakening proof commits |
| Full-frontier snapshots, compression, hashing | Scales with saved bytes and snapshot count | Incremental immutable export units and streaming hashes, not repeated whole-run archives |
| Arithmetic / normalization / memory stalls | Scales with work and expression size | Does not disappear by waiting longer; needs representation or hardware/kernel improvement |
| Swap / OOM | Nonlinear at memory threshold | Admit work by memory; this is where r8i can change feasibility |

Illustration using the recorded 44.272-second readiness interval plus the observed 2.114-second job gap, rounded to **46.386 seconds**, excluding export. This is a latency illustration, not a pricing forecast:

| One job's useful computation | Setup fraction of elapsed setup+compute |
|---:|---:|
| 6 s | 88.5% |
| 60 s | 43.6% |
| 600 s | 7.2% |
| 3600 s | 1.3% |

For a warm existing VM, amortizing 2.114 seconds over a 600-second job is only 0.35%. For a session containing N jobs, boot contributes about `44.272/N` seconds per job. Thus a negligible small-job speedup may be irrelevant to a six-hour calculation, while avoiding frequent pool restarts or repeated multi-gigabyte exports can remain important.

But an additive fixed penalty does not fit all the current gap. Adjusted AWS-minus-Mac differences are 1.487 seconds for 5_2 and 2.381 seconds for 6_1. Fitting an affine line through only these two means would give approximately `T_AWS = 1.75*T_Mac - 0.25`, an unphysical negative fixed intercept. This is **not a predictive fit**—two different knots cannot identify a scaling model—but it demonstrates why the evidence does not justify calling the whole gap a constant cloud tax. Annihilation alone scales from 0.942 vs 0.500 seconds to 2.227 vs 1.234 seconds. A slower kernel remains plausible even when setup is amortized.

## The real capacity difference: 24 GiB versus 232 GiB usable container budget

A read-only local `sysctl` reports **25,769,803,776 bytes = 24 GiB RAM**, with 18 physical and 18 logical CPUs. The saved cloud command sets `--memory 232g --memory-swap 232g` on a 256 GiB r8i.8xlarge. This disables extra container swap allowance and leaves room for host services. The container ceiling is **9.67x the Mac's entire physical RAM**, before allowing for the Mac OS and other applications. This is a more concrete reason to rent r8i than pretending it has more physical cores: it has 16 physical cores/32 SMT threads.

Capacity does not automatically accelerate a 375 MiB case. It can, however:

- Hold a much larger frontier without swapping or failing.
- Run more substantial independent slides at once while staying within the memory budget.
- Retain shared polynomial pools, cached immutable inputs and useful filesystem cache.
- Avoid checkpoint/restart churn forced by local memory pressure.

The small-knot samples do not demonstrate that crossover. To test it, use authorized prepared-diagram slices with increasing **measured state/template bytes**, not knot name or crossing count alone. First compute peak-memory projections from existing preparation receipts. If a slice safely needs more than the local machine can hold, there is no reason to induce local swapping merely for a benchmark: the relevant comparison is remote completion versus local out-of-memory risk or an existing smaller-memory algorithm.

A simple conditional break-even illustrates this: if the cloud's in-memory compute is `k=1.7` times local in-memory compute, a local memory-pressure slowdown `s` makes the cloud faster once `s > k + (F_cloud-F_local)/T_local_in_memory`, ignoring different parallelism. This is a sensitivity formula, **not evidence that s is currently large**. For long tasks the fixed term shrinks; crossing the memory boundary can dominate the entire 1.7x per-core disadvantage.

More independent CPU tasks can also improve cloud throughput, but the Mac has 18 cores and can parallelize too. The cloud-specific opportunity is keeping *more memory-heavy tasks resident*, not assuming 32 vCPUs beat 18 physical cores. The existing 2.84x cohort gain demonstrates underused capacity relative to sequential cloud execution, not superiority to a concurrent Mac cohort.

## Known cloud configuration and targeted changes

### Keep compute local to EBS; minimize control-plane dependency

The saved supervisor bind-mounts `/work` read-only and `/results` on persistent EBS, sets `--network none` for the computation container, and sends S3 status **once after each container job**, not per checkpoint. Therefore the earlier hypothesis of an S3 round trip on every mathematical write is false for these optimized runs. Preserve that design.

For many short jobs, make status upload time-based/coalesced and asynchronous with a final durable receipt; do not block dispatch of the next job on a network status request. SSM should start/inspect/stop one local supervisor, not shepherd every slide. For long jobs, the present sparse status calls are unlikely to matter. Keep authoritative job state local and recoverable if SSM disconnects.

The AMI already contains the prepared Docker image. Verify its digest and necessary runtime in the preflight, then reuse it. Starting a new container does not inherently redownload a local image. A fresh volume restored from a snapshot can have first-read initialization latency; AWS documents this. Reusing the retained data volume avoids repeatedly restoring it; read only needed input files before a latency experiment rather than paying to initialize an entire large volume blindly. [EBS initialization](https://docs.aws.amazon.com/ebs/latest/userguide/initalize-volume.html).

### Treat gp3 as network-attached block storage, not local NVMe

r8i is EBS-only. Its documented baseline EBS channel is **10,000 Mbps / 1,250 MB/s / 40,000 IOPS**; the saved data volume is 100 GiB gp3, but its actual provisioned IOPS/throughput should be read from the retained configuration receipt before attributing a limit. A default gp3 volume's 3,000 IOPS and 125 MiB/s would be much below the instance channel. AWS describes gp3 latency in single-digit milliseconds. [Instance limits](https://docs.aws.amazon.com/ec2/latest/instancetypes/mo.html), [gp3 characteristics](https://docs.aws.amazon.com/ebs/latest/userguide/general-purpose.html).

A Mac SSD can have materially different durable-write latency. Batching a thousand tiny FULL-sync transactions is therefore more valuable on EBS even though batching is portable code. After the previous repairs, final matrix publication is only ~45 ms; it is not the whole I/O path. Worker-shard imports total ~0.45–0.47 seconds across 26 tasks for 6_1, while worker transaction times overlap and must not be summed as critical-path elapsed time. Inspect per-worker barriers and disk queue/latency before changing gp3 settings.

Provision more IOPS for a measured IOPS-bound queue, throughput for a measured large-sequential-write limit, or test io2 only for measured durable-write latency sensitivity. Do not increase all three or buy bandwidth weighting by default. AWS exposes an EBS-favoring bandwidth setting, but increasing the instance channel does not help a 125 MiB/s volume below its channel limit. [AWS EBS I/O model](https://docs.aws.amazon.com/ebs/latest/userguide/ebs-io-characteristics.html), [bandwidth weighting](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/configure-bandwidth-weighting.html).

### Warm worker reuse must be explicit and memory-bounded

A useful cloud session runs a frozen work queue under one warm Sage service, avoids fresh interpreter/import cost for each tiny job, and reuses immutable preparation sources. Each job still has its own source/input-bound store, task IDs and output receipts. Reset mutable mathematical/session state, close Store connections before fork, and cap worker lifetime or recycle workers when private memory growth requires it.

Do not keep the present closure/global-function mechanism alive across unrelated work without redesign: persistent workers inherit `_FUNCTION` once and do not see later parent assignments. Use explicit immutable job descriptors and an initialized module-level dispatcher; keep per-job exceptions from contaminating later jobs. That is a concrete cloud-batch improvement, not permission for unsafe global caches.

For a single long job with three pools, the saved two-second import gap may be irrelevant. For hundreds of 3–6-second cases, warm reuse and cohort dispatch can materially lower cost per certificate. Test with a short already-authorized batch and exact outputs; there is no need to re-run all standalone baselines.

### Distinguish genuine machine limits from speculative cloud folklore

- **No CPU credits:** r8i is fixed-performance, not a T-series credit instance. AWS describes dedicated physical cores and memory for fixed-performance Nitro instances. Generic claims that another tenant steals the same core through SMT are inconsistent with that design. System activity, shared resources and performance variation can still exist; inspect steal time/counters if observed, rather than invoking noisy neighbors as the explanation. [AWS Nitro isolation](https://docs.aws.amazon.com/whitepapers/latest/security-design-of-aws-nitro-system/the-ec2-approach-to-preventing-side-channels.html).
- **Container CPU ceiling:** the saved command requests 32 CPUs, matching 32 vCPUs; `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS`, and `MKL_NUM_THREADS` are one. This is not evidence of a one-core container cap. Check actual `cpu.max`, `cpu.stat` throttling deltas and allowed CPU set during a candidate. Docker's CPU flag is a quota, not a physical-core pin. [Docker constraints](https://docs.docker.com/engine/containers/resource_constraints/).
- **vNUMA and SMT:** inspect topology exposed in this exact guest. Do not assume two NUMA nodes from an Intel brand or pin both SMT siblings as if they were independent cores. If there is no measured remote-memory penalty, NUMA changes are not a justified fix.
- **Sustained versus short-run clocks:** a server's sustained operating point and a desktop's short burst behavior can differ. The advertised 3.9 GHz and these seconds-long tests do not measure thermal behavior of a multi-hour workload. Record effective frequency and throttling while doing a useful long slice; do not invent a desktop throttling advantage for the server.

## Final preservation can become the long-job bottleneck

The present supervisor creates one gzip tar of all results and source variants, then uploads it, and computes its SHA-256 using `archive.read_bytes()`. That worked for 750 MB. It is not suitable without review for a 100+ GiB checkpoint archive: a full archive read allocates a huge buffer, gzip may become a serial CPU tail, a second full copy consumes disk space, and the 150-second finalization reserve may be inadequate. These costs grow with output, so they do **not** disappear relative to runtime if checkpoint volume grows just as quickly.

Concrete preparation changes:

1. Stream hashing and archive generation; avoid a memory-sized full-archive buffer.
2. Export completed immutable job/shard generations incrementally, record content hashes and publish a final manifest last. Do not upload a live SQLite main file while its WAL is active. Quiesce or use the backup API.
3. Estimate remaining export time from pending bytes and observed compression/upload rates. Stop admitting new work when the deadline leaves only the bounded export reserve.
4. Preserve every committed generation on EBS even if final remote upload fails. Report separately `local_durable`, `remote_verified`, and `instance_stopped`.
5. Consider a consistent EBS snapshot as a recoverability mechanism when copying an enormous database would dominate the deadline. Snapshots are incremental and asynchronous; request after quiescing/flushing, retain EBS, and verify completion later. A snapshot request alone is not a completed S3 artifact or independently checked certificate. [EBS snapshots](https://docs.aws.amazon.com/ebs/latest/userguide/ebs-snapshots.html), [snapshot consistency](https://docs.aws.amazon.com/ebs/latest/userguide/ebs-creating-snapshot.html).

Never keep r8i running indefinitely for an upload. A later separately authorized lightweight export task could finish a retained copy; the current supervisor must have a bounded stop behavior and an honest incomplete-export receipt.

## Minimum experiments and economics

No new baseline-only run is proposed. On the next authorized cloud session:

1. Reuse the AMI/image/volume; record setup timestamps, effective constraints and provisioned EBS values once.
2. Use one existing small batch to validate warm service/cached immutable sources and compare end-to-end batch time with the saved cohort record. Do not confuse mathematical-cache hits with execution speed.
3. Run only prepared-diagram slices needed to measure growing frontier memory, task duration and IPC/checkpoint bytes. Increase slice size adaptively; stop before local memory pressure and before the authorized cloud budget. Do not start 6_2/8_11 annihilation merely to gather these figures.
4. Apply only the intervention supported by the slice: batching for commit latency, more IOPS for a measured queue, more simultaneous slides for idle CPU with memory headroom, or representation changes for growing compute. Keep exact polynomial outputs, immutable receipts and killed-worker recovery gates.

For an hourly instance rate R, compute cost is `R * billed_seconds / 3600`, plus EBS/snapshots/storage/transfer charges. On-Demand has a 60-second minimum and then per-second billing for applicable Linux usage; use the account's actual rate, not a cached quote. [AWS billing](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/ec2-on-demand-instances.html). For one six-second job, lifecycle dominates cost; for hours of resident work, throughput and memory fit dominate. A warm idle gap should be kept only if avoiding the next boot/setup costs more than the idle interval under the actual stop/start and storage model.

The success criteria are now separate: **small-job latency**, **useful heavy-work throughput**, **largest exact job that fits without swap**, **cost per durable certificate**, and **bounded recovery/export time**. Cloud logistics can improve the latter four even if the Mac remains faster on one tiny certificate. That is the defensible reason to prepare for r8i; the existence of a fixed overhead is not evidence that every larger knot must become faster remotely.
