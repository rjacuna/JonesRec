# Independent r8i architecture audit

Date: 2026-10-17. Audited checkout: `16b7d7c7` on `awsoptimization`. This is a plan, not a claim of global optimality or a measured new speedup. No AWS machine was started and no production code was changed for this audit.

## Assessment

The best immediate target is the serial exact-arithmetic path after diagram evaluation. A wider worker pool, more RAM, AVX-512, or faster S3 transfers is not by itself a demonstrated remedy. Preserve the optimized diagrams, compact boundary states, polynomial sharing and durable immutable store; change representation and scheduling only behind exact equivalence checks.

The prior comparison included optional replay. With replay removed, subtraction from the historical medians gives approximately 5.89 seconds on r8i and 3.51 seconds on the Mac for 6_1. These are **derived estimates**, not new no-replay measurements: separately computed stage medians need not sum to a total median. Establish a new v1.36.1 no-replay baseline before claiming another speedup.

The machine offers **16 physical cores and 32 vCPUs with two SMT threads per core**, not 32 independent cores. AWS identifies its processor family as custom Intel Xeon 6 / Granite Rapids; the family advertises 3.9 GHz sustained all-core turbo and DDR5-7200. The advertised clock is not a measurement of the guest's frequency during these runs. [AWS CPU options](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/cpu-options-supported-instances-values.html), [AWS processor specification](https://docs.aws.amazon.com/ec2/latest/instancetypes/mo.html), [AWS R8i](https://aws.amazon.com/ec2/instance-types/r8i/).

## Evidence and its limits

Inspected: `NOTES.md` (parallel implementation and 2026-10-14 arithmetic patch notes); `aj/ore_patch.py`, `aj/ore_arithmetic.py`; `twobridge/quantum_longitude.py`, `annihilation_checks.py`, `parallel_backend.py`, `compact_packed.py`, `skein_store.py`, `certify_knot.sage`, `enhanced_certification.py`; frozen benchmark and cloud research harness; `RESULTS.md`, `results.json.gz`; `out/native_comparison_1792167080431461000/summary.json`.

Recorded three-repeat medians, same optimized mathematical implementation and frozen inputs, historically including replay:

| Work | Native Mac | r8i | r8i / Mac |
|---|---:|---:|---:|
| Complete 5_2 | 3.106 s | 5.331 s | 1.72 |
| Complete 6_1 | 5.233 s | 8.961 s | 1.71 |
| 6_1 diagram evaluation | 1.070 s | 1.827 s | 1.71 |
| 6_1 matrix construction | 0.542 s | 0.711 s | 1.31 |
| 6_1 publication | 0.006 s | 0.045 s | 7.50 |
| 6_1 longitude identities | 0.627 s | 0.950 s | 1.52 |
| 6_1 annihilation | 1.234 s | 2.227 s | 1.80 |
| 6_1 optional replay | 1.723 s | 3.071 s | 1.78 |

Stage medians are not additive. Longitude plus annihilation are about 54% of the estimated no-replay r8i time. Eliminating publication would save less than 1%. Historical 1-to-16-worker scaling is only 10.697/8.961 = 1.19x for the full 6_1 run; it also includes replay. Three concurrent distinct knot runs delivered 2.84x batch throughput, but that is not single-knot latency improvement. Those small jobs peaked near five sampled CPU equivalents and 759 MiB sampled memory, so they provide no evidence of exhausting memory bandwidth or 256 GiB RAM.

These data support a serial critical-path diagnosis, not a definitive processor-only explanation. AWS uses Python 3.12.3 and the native build Python 3.14.7, both Sage 10.10. GMP/FLINT/Singular builds, OS, filesystem, process startup, compiler flags and allocation behavior also differ. Do not call the 1.7x gap a measured Xeon IPC deficit. The local Linux/amd64 emulated image is a compatibility test, not a native performance proxy for r8i.

## Code findings

1. **Exact algebra is still normalized repeatedly.** `certify_knot.check` constructs successive semilinear vector powers and adds rational vectors into the residual. Each next power depends on its predecessor. `forward` checks two inverse identities by columns, presently serially. `check.convert` builds substituted polynomials by repeated sums before denominator regularity checks. Those are precise profiling targets. Do not assume every cost lies in the Python interpreter: polynomial GCD/multiplication may already execute in Sage's native dependencies.

2. **There is an existing exact representation to adapt.** `annihilation_checks.orbit_rows` clears the transition denominator, propagates primitive polynomial rows with a shared scalar, and verifies every orbit link plus final dependence. This is not a drop-in replacement: it uses a different coordinate ring/action convention. Derive the corresponding column-vector recurrence for the actual `FM` action and verify the conversion, orientation and all denominator premises. Never reuse only its final dependence and omit its link checks.

3. **The Ore patch does not automatically optimize this path.** `ore_patch._arithmetic_patch` specializes scalar multiplicative univariate sigma maps and preserves fallback behavior for other maps; `ore_arithmetic.scaled_polynomial_shift` avoids normalization on reduced inputs. The current U/V route imports the separate `quantum_longitude.shift_meridian`, which clears coefficient denominators and normalizes once. It does not install the Ore patch. A local emulation smoke test is not actual remote validation. Shared representation principles are relevant; indiscriminate monkey-patching or `reduce=False` on arbitrary unreduced rational expressions is not justified.

4. **Current process architecture is sensible but incomplete for larger jobs.** `ProcessMap` explicitly forks; nested maps become serial, jobs write private SQLite shards, and parent imports are exact and immutable. `ordered_map` caps workers by job count. A new pool is created for each map; captured matrices inherited through fork can benefit from copy-on-write, while returned Sage values are pickled. The pending queue is bounded by item count (`2*width`), not payload bytes, and `map()` retains the full result list. Large polynomial or frontier results could therefore make transport and memory dominant even though they do not dominate these tiny cases.

5. **The compact frontier avoids major duplication, but object work remains.** `compact_packed.step` accumulates destination dictionaries, computes canonical signatures and freezes a shared polynomial pool. Checkpoints encode byte keys and big integers as hex inside canonical JSON, with copies/sorting/hashing. A typed native loop helps only if these operations become measured hot spots. Merely Cythonizing calls that still manipulate Python dictionaries/Sage objects may do little.

6. **Persistence is already substantially repaired.** Bounded facts, connection scopes, verified parent source reuse and FULL SQLite synchronization reduced 6_1 measured writes from roughly 496 to 61.5 MiB. Keep those properties. Increasing gp3 bandwidth is not indicated by the 45 ms publication stage; measure checkpoint stalls and disk queues before buying IOPS.

## Prioritized implementation and experiments

### 0. Rebaseline and collect attribution before changing algorithms

Use the saved best presentations and same frozen input hash, fresh output stores, replay absent by default, no Hhat. Record setup/startup separately from U evaluation, U reduction/publication, V evaluation/reduction/publication, longitude construction, inverse identity checks, orbit propagation, residual combination, regularity conversion/checks, serialization and final publication. First test 5_2 and 6_1; do not substitute new diagrams or include cached recovery in fresh-computation timings.

Run one warmup and at least five unprofiled alternating baseline/candidate trials; report median and range, and repeat if drift exceeds 5%. Profile a separate invocation to avoid counting instrumentation overhead as production cost. Time both wall and process CPU; collect child CPU, process RSS/PSS, minor/major faults, context switches, cgroup `memory.peak`/`memory.events`/`cpu.stat`/I/O and EBS queue metrics. If permitted, use native sampling or `perf stat/record` to locate GMP/FLINT/GCD/allocator kernels; distinguish unsupported PMU access from an absence of hotspots.

Capture `lscpu -e`, allowed CPU affinity, `/sys/.../thread_siblings_list`, NUMA topology, container CPU quotas and memory limits. Capture Python/Sage/GMP/FLINT/Singular versions, loaded library paths, build/compiler configuration, image digest and CPU flags. Inspect existing receipt data first. Do not infer NUMA node count from instance size.

### 1. Avoid rational growth before introducing more workers

Prototype a separate backend for semilinear orbit propagation using a primitive polynomial vector and one shared scalar, or a fraction-free recurrence. Construct substitutions sparsely, including denominator-regularity conversion. Cache immutable shifted coefficient representations within a bounded per-process work scope. Preserve actual coefficient domains and both boundary signs.

Compare old/new forward matrix, every intermediate orbit vector, residual and regularity witness exactly on all five saved small knots plus randomized small rational inputs. Test zeros, negative Laurent powers, nontrivial coefficient denominators, poles, orientation changes and intentionally altered operators. Record expression support/degree/bit growth as well as time. Preserve source-bound identities; do not silently read old numerical output as a new-backend success.

This is the highest-priority algorithmic candidate because it attacks the remaining serial work. Stop the candidate if coefficient explosion increases time or peak memory, or if five-repeat total no-replay median does not improve at least 5% on 6_1 without a material regression on 5_2. A failed optimization is a recorded result, not a reason to weaken checks.

### 2. Parallelize coarse independent algebra tasks with one budget

First try columns of each inverse identity and independent regularity denominators, with cost-aware batching and serial thresholds. Within one orbit step, output rows of matrix-vector multiplication are independent, but each next vector still has a barrier; this is a later experiment for larger ranks. Never distribute single scalar additions across processes.

Use one scheduler budget for all parents, workers and native library threads. Test 1/2/4/8/16 physical-core workers, then 32 SMT workers as a distinct experiment. Prefer one sibling per physical core initially; do not hardcode consecutive CPU numbers. A larger worker count can lose to serialization, copy-on-write faults and cache competition. Calibrate break-even task cost from actual payloads. Baseline native library threads at one per process to avoid oversubscription, but record and separately test libraries that genuinely parallelize these kernels.

Persistent worker pools require explicit worker initialization/input identities; simply retaining the current `_FUNCTION` global is incorrect when inherited closures change. No SQLite connection, Store session, lock or background thread may span the fork boundary. The parent must remain safe to fork; read-only Sage caches can still dirty copy-on-write pages through reference counting. Python 3.12 warns about detectable multithreaded fork, and 3.14 changed POSIX defaults away from fork; this code explicitly opts in, so test that contract on both builds. [Python multiprocessing](https://docs.python.org/3/library/multiprocessing.html).

Compare persistent fork against isolated process initialization only after measuring fork/setup cost. Do not switch to forkserver/spawn without solving Sage parent identity and closure serialization. Require exact outputs for different worker counts and completion orders, real worker death, retry and resume. Retain U-before-V publication.

### 3. Bound memory and transport by bytes

Instrument pickling, IPC bytes, shard-import time and peak in-flight result bytes. Add a byte-budgeted admission policy alongside the existing count cap; cap the count with the actual pool size rather than requested global width. Stream reductions when possible instead of retaining all results. For large immutable results, return content hash/location/summary and verify from a worker shard or a versioned binary blob instead of transferring the same full polynomial twice.

A binary checkpoint experiment needs a canonical schema (endianness, arbitrary-precision signed integers, ordering, validation, content hash), explicit format version and tested legacy import. Preserve canonical mathematical identity and byte-for-byte corruption detection; never replace persisted safe data with arbitrary executable pickles. Do not claim JSON replacement matters until serialization accounts for a meaningful share of runtime.

Start memory admission conservatively from measured per-job peak with headroom for two frontiers, normalization temporaries, parent/import copies and filesystem cache. PSS/cgroup totals matter more than summed RSS after fork. Release transient Futures and batches promptly. Native allocator or `MALLOC_ARENA_MAX` changes are experiments only; reject them if they increase tail latency or memory. Neither disabling garbage collection globally nor allocating all 256 GiB is a performance plan.

### 4. Tune runtime and Xeon only after locating the hot kernel

Compare matched Linux builds on the **same r8i**, holding source/data constant: existing environment versus a compatible newer Python/library build, then individually attributable dependency/compiler variants. Keep the known image and rollback artifacts. A new runtime must pass source-bound Ore arithmetic/factor regressions remotely if that route will be used, plus U/V tests. Do not assert that Python 3.14 alone explains the difference.

Intel documents AVX-512 on Xeon 6 P-cores. Check the guest's actual exposed flags, compiler dispatch and which library kernels execute; family capability is not evidence our Python dictionary or rational-GCD path vectorizes. AMX floating matrix instructions do not directly accelerate exact rational polynomial arithmetic. [Intel Xeon 6 architecture](https://www.intel.com/content/www/us/en/support/articles/000098612/processors/intel-xeon-processors.html).

Only build a typed Cython/C++ kernel for a measured interpreter hotspot (for example frontier transition accumulation or packed coefficient shifts). Keep arbitrary precision and overflow handling exact; retain scalar fallback and differential tests. A general `-march=native` rebuild can lose AMI portability and should not precede profiling. Inspect supported Sage build options and dependencies rather than assuming one compiler flag optimizes every component. [Sage build guide](https://doc.sagemath.org/html/en/installation/source.html).

If multiple NUMA nodes are exposed and remote-memory effects are measured, test node-local placement and first-touch worker allocations against default placement. If one node is exposed, NUMA tuning is not applicable. Keep SMT enabled for the initial affinity experiment; changing instance CPU options is unnecessary to compare one sibling per core. AWS permits one thread per core where disabling SMT is later justified. [AWS CPU configuration](https://docs.aws.amazon.com/en_en/AWSEC2/latest/UserGuide/instance-specify-cpu-options.html).

### 5. Keep local persistence and asynchronous cloud export

Use a bind-mounted persistent EBS directory, not container writable overlay or S3-mounted storage, for SQLite and checkpoints. EBS survives stop/start; do not confuse that with volatile instance-store disk. [AWS EBS persistence](https://docs.aws.amazon.com/ebs/latest/userguide/EBSFeatures.html). gp3 includes 3,000 IOPS and 125 MiB/s; tune only if actual queue depth, throughput or sync latency demonstrates a limit. [AWS gp3](https://docs.aws.amazon.com/ebs/latest/userguide/general-purpose.html).

Quiesce/checkpoint SQLite or use its backup API before exporting a consistent database snapshot; copying a live main database alone can omit WAL transactions. Upload immutable checkpoint generations at coarse boundaries/background opportunities and a final consistent generation at completion. Publish a verified archive manifest last, including hash/size/source/input identity. Separate local durable completion from remotely verified export completion.

The supervisor should have a computation deadline and bounded final-sync interval, followed by stop; do not let upload failure keep the instance running indefinitely. Leave the locally committed generation intact and report a pending export for later recovery. Test SIGTERM, SIGKILL, process-tree cleanup, full disk, lost SSM connection and failed upload. Extend the existing supervisor rather than add a second competing owner of the job lifecycle.

## Acceptance and decision sequence

For every accepted candidate: exact U/V and forward matrix equality, exact zero residual, unchanged denominator/orientation premises, U published before V, source/input-bound immutable work, resume without false cache success, corrupted-data rejection, and no default replay/Hhat. Optional replay remains available as a separately measured validation run. A replay test during development does not justify re-enabling it by default.

Sequence: (1) no-replay baseline and substage attribution; (2) fraction-free/sparse algebra prototype; (3) coarse algebra parallelism and byte limits; (4) only then selected native kernels/runtime tuning; (5) controlled 6_2 scaling before any 8_11 claim. Larger-knot experiments require their own authorization/resources. Use exact reduced representative inputs first, not a full expensive run merely to discover a transport bottleneck.

Report separately: single-knot latency, multi-knot throughput, cost per completed certificate, peak memory and recovery latency. Matching the old Mac time is not sufficient: any generic algorithm improvement must be rerun on the Mac too. Closing the hardware-relative gap is not guaranteed, but the code has concrete, testable routes to lower total certification time.
