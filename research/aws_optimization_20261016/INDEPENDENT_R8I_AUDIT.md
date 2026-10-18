# Independent r8i architecture audit

Date: 2026-10-17. Audited checkout: `16b7d7c7` on `awsoptimization`. Revised after a primary-literature and industry-documentation review. This is a plan, not a claim of global optimality or a measured new speedup. No AWS machine was started and no production code was changed for this audit. The user explicitly chose to reuse existing timings rather than rerun a no-replay baseline.

## Cloud-specific correction to the original emphasis

The first two versions prioritized portable algebra improvements and underdeveloped the cloud logistics question. [CLOUD_LOGISTICS.md](CLOUD_LOGISTICS.md) now separates timed computation from startup/export, derives fixed-overhead figures from saved receipts, and identifies the actual hardware advantage: the Mac has **24 GiB RAM**, while the r8i computation container permits **232 GiB**. Its larger memory can support heavier resident slides and avoid local memory pressure; its 16 physical cores are not more than the Mac's 18. The reported 1.68x arithmetic gap excludes boot/import/export overhead, so those overheads cannot fully explain that ratio.

Prioritize two tracks: cloud preparation (safe warm batches, memory-aware admission, EBS commit batching and scalable final preservation) and portable algebra work. Judge the first by heavy-work throughput, memory fit and cost, not only a five-second certificate latency.

## Assessment

The best immediate target is the serial exact-arithmetic path after diagram evaluation. A wider worker pool, more RAM, AVX-512, or faster S3 transfers is not by itself a demonstrated remedy. Preserve the optimized diagrams, compact boundary states, polynomial sharing and durable immutable store; change representation and scheduling only behind exact equivalence checks.

The baseline is already sufficient. **Do not rerun merely to remove replay.** Subtract each recorded trial's replay stage from that same trial's total and then take medians. The arithmetic, source-file hashes and all twelve trial rows are retained in `replay_adjusted_baseline.json`. This removes the explicitly timed replay; it does not simulate every possible ancillary difference in v1.36.1.

| Knot | Mac, replay subtracted | r8i, replay subtracted | Ratio |
|---|---:|---:|---:|
| 5_2 | 2.315739 s | 3.803082 s | 1.642x |
| 6_1 | 3.510190 s | 5.890843 s | 1.678x |

The actual three adjusted r8i 6_1 trials are 5.906156, 5.847475 and 5.890843 seconds; Mac trials are 3.500149, 3.544508 and 3.510190 seconds. Existing timings are the control for deciding where to invest. Future runs should test a concrete changed implementation, not repeat known work solely to rebaseline.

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

Stage medians are not additive. Longitude plus annihilation are about 54% of the replay-adjusted r8i 6_1 time. Eliminating publication would save less than 1%. Historical 1-to-16-worker scaling is only 10.697/8.961 = 1.19x for the full 6_1 run; it also includes replay. Three concurrent distinct knot runs delivered 2.84x batch throughput, but that is not single-knot latency improvement. Those small jobs peaked near five sampled CPU equivalents and 759 MiB sampled memory, so they provide no evidence of exhausting memory bandwidth or 256 GiB RAM.

These data support a serial critical-path diagnosis, not a definitive processor-only explanation. AWS uses Python 3.12.3 and the native build Python 3.14.7, both Sage 10.10. GMP/FLINT/Singular builds, OS, filesystem, process startup, compiler flags and allocation behavior also differ. Do not call the 1.7x gap a measured Xeon IPC deficit. The local Linux/amd64 emulated image is a compatibility test, not a native performance proxy for r8i.

## Quantified opportunity, before further computation

These are optimistic ceilings derived from recorded stage times, not forecasts. Using the median adjusted 6_1 total `T=5.890843`, longitude `L=0.949869`, annihilation `A=2.227477` and diagram `G=1.827316`, changing only a stage gives `T_new = T - stage + stage/speedup`. Individual stage medians are used for sensitivity analysis, so the totals are approximate.

| Hypothetical change | Approximate 6_1 time | Consequence |
|---|---:|---|
| Make publication free | 5.846 s | Below 1% opportunity; do not prioritize |
| Make every diagram evaluation free | 4.064 s | Still slower than the 3.510 s recorded Mac control |
| Make longitude checks 5x faster | 5.131 s | Only 1.15x total, despite a large local speedup |
| Halve longitude plus annihilation | 4.302 s | Useful 1.37x total, but does not close the gap |
| Make longitude plus annihilation 4x faster | 3.508 s | Approximately reaches the recorded Mac control |

Thus closing the entire gap by algebra alone requires roughly a **75% reduction in those algebra stages**. For 5_2, those stages are only about 42% of adjusted time; erasing them altogether is barely enough to reach the Mac control. This argues for a combination of cheaper algebra and cheaper task/diagram overhead, not a single 32-worker switch. Improvements that also run on the Mac will move its control time too.

CPU seconds close to wall seconds do not distinguish arithmetic execution from cache/DRAM stalls: those stalls also count as CPU time. The existing evidence rules out a dominant blocking-I/O explanation for the algebra stages but does not identify the native kernel. Intel's top-down method separates core-bound and memory-bound categories; use it or equivalent counters only to answer a concrete unresolved hypothesis. [Intel top-down analysis](https://www.intel.com/content/www/us/en/docs/vtune-profiler/cookbook/2024-0/top-down-microarchitecture-analysis-method.html).

## Why the literature changes the priorities

The supporting review and source-to-code matrix are in [R8I_LITERATURE_EVIDENCE.md](R8I_LITERATURE_EVIDENCE.md). Its most important conclusions are:

- Bareiss supports avoiding fraction creation in elimination, but it does not establish that whole-orbit GCD normalization is faster. The later fraction-free literature explicitly documents common-factor growth and expensive GCD removal. Therefore local denominator-cleared identity checks precede the shared-scalar rewrite. [Bareiss, 1968](https://www.ams.org/mcom/1968-22-103/S0025-5718-1968-0226829-0/S0025-5718-1968-0226829-0.pdf), [Middeke–Jeffrey–Koutschan](https://arxiv.org/pdf/2005.12380).
- Work/span theory puts a lower bound at the critical path, and the Cilkview work shows why scheduling/communication costs must be charged to it. Our 6_1 orbit has only five sequential transitions, each with five output entries; inverse checking has two groups of five columns. These are small, bounded batches, not hundreds of independent cores' worth of work. The theorem for a work-stealing scheduler is not a guarantee for Python process pools. [Blumofe–Leiserson](https://www.cs.utexas.edu/~venkatar/sys_perf_analysis/ws_theory.pdf), [He–Leiserson–Leiserson, Cilkview](https://www.csd.uwo.ca/~mmorenom/CS433-CS9624/Resources/p145-he.pdf).
- Finite-field libraries achieve native throughput by changing arithmetic representation and using word-sized kernels. This supports a modular route only after symbolic growth warrants it; it does not imply that replacing the BLAS library accelerates Q(M)(t) arithmetic. Tiny 4x4 and 5x5 polynomial matrices are unlike the large dense field benchmarks. [Dumas–Pernet](https://arxiv.org/pdf/1204.3735), [FFLAS-FFPACK](https://linalg.org/linbox/fflas-ffpack/).
- The most directly relevant x86 test is whether current big-integer/polynomial kernels use the intended native implementation. GMP already selects size-dependent multiplication algorithms and can dispatch optimized x86 routines in a fat build. Inspect before rebuilding or writing SIMD. [GMP multiplication algorithms](https://gmplib.org/manual/Multiplication-Algorithms), [GMP build options](https://gmplib.org/manual/Build-Options).

## Modular alternative: reserve for measured expression growth

A symbolic-prime representation can make coefficient arithmetic word-sized and parallel over primes. Keep t and M symbolic; specialize only rational coefficients modulo good primes. In a future deterministic modular zero test, clear all rational denominators, derive a proven bound H for every integer coefficient of the resulting polynomial identity, and accumulate distinct good primes whose product exceeds 2H. Zero modulo all those primes then proves integer coefficients zero. Degree bounds and complete polynomial support representation are essential; random point evaluations alone are not an exact annihilation proof. Alternatively reconstruct candidate polynomial/scalar witnesses and check every identity exactly over characteristic zero, as the current modular tooling already does.

The repository's `annihilation_orbit_crt.py` **already** computes symbolic-parameter kernels over small primes, rejects bad images, reconstructs, and requires an exact characteristic-zero dependence. Its input currently requires saved orbit rows, so simply invoking it does not avoid building the expensive orbit. A useful new modular route must move the expensive part into modular arithmetic and account for reconstruction and final exact verification. These are implementation differences, not a missing package installation.

For 5_2/6_1 this is a lower-priority crossover experiment: with ranks four/five and orders four/five, startup and CRT may exceed savings. For large symbolic coefficients it may outrun primitive fraction-free propagation. Compare end-to-end time and peak space including CRT/verification; stop once the measured cost exceeds the exact reference without clear growth advantage. The certificate remains exact and contains full U/V. The literature on linear-time interactive certificates uses randomized verification/cryptographic assumptions in some variants; it is informative but **not a drop-in replacement** for this project's exact acceptance rule. [Dumas et al., Krylov certificates](https://arxiv.org/abs/1507.01083), [Dumas–Kaltofen](https://arxiv.org/abs/1401.4567).

## Code findings

1. **Exact algebra is still normalized repeatedly.** `certify_knot.check` constructs successive semilinear vector powers and adds rational vectors into the residual. Each next power depends on its predecessor. `forward` checks two inverse identities by columns, presently serially. `check.convert` builds substituted polynomials by repeated sums before denominator regularity checks. Those are precise profiling targets. Do not assume every cost lies in the Python interpreter: polynomial GCD/multiplication may already execute in Sage's native dependencies.

2. **There is an existing exact representation to adapt.** `annihilation_checks.orbit_rows` clears the transition denominator, propagates primitive polynomial rows with a shared scalar, and verifies every orbit link plus final dependence. This is not a drop-in replacement: it uses a different coordinate ring/action convention. Derive the corresponding column-vector recurrence for the actual `FM` action and verify the conversion, orientation and all denominator premises. Never reuse only its final dependence and omit its link checks.

3. **The Ore patch does not automatically optimize this path.** `ore_patch._arithmetic_patch` specializes scalar multiplicative univariate sigma maps and preserves fallback behavior for other maps; `ore_arithmetic.scaled_polynomial_shift` avoids normalization on reduced inputs. The current U/V route imports the separate `quantum_longitude.shift_meridian`, which clears coefficient denominators and normalizes once. It does not install the Ore patch. A local emulation smoke test is not actual remote validation. Shared representation principles are relevant; indiscriminate monkey-patching or `reduce=False` on arbitrary unreduced rational expressions is not justified.

4. **Current process architecture is sensible but incomplete for larger jobs.** `ProcessMap` explicitly forks; nested maps become serial, jobs write private SQLite shards, and parent imports are exact and immutable. `ordered_map` caps workers by job count. A new pool is created for each map; captured matrices inherited through fork can benefit from copy-on-write, while returned Sage values are pickled. The pending queue is bounded by item count (`2*width`), not payload bytes, and `map()` retains the full result list. Large polynomial or frontier results could therefore make transport and memory dominant even though they do not dominate these tiny cases.

5. **The compact frontier avoids major duplication, but object work remains.** `compact_packed.step` accumulates destination dictionaries, computes canonical signatures and freezes a shared polynomial pool. Checkpoints encode byte keys and big integers as hex inside canonical JSON, with copies/sorting/hashing. A typed native loop helps only if these operations become measured hot spots. Merely Cythonizing calls that still manipulate Python dictionaries/Sage objects may do little.

6. **Persistence is already substantially repaired.** Bounded facts, connection scopes, verified parent source reuse and FULL SQLite synchronization reduced 6_1 measured writes from roughly 496 to 61.5 MiB. Keep those properties. Increasing gp3 bandwidth is not indicated by the 45 ms publication stage; measure checkpoint stalls and disk queues before buying IOPS.

## Prioritized implementation and experiments

### 0. Use saved controls; collect attribution only for concrete candidates

Use the saved best presentations and same frozen input hash, fresh output stores, replay absent by default, no Hhat. Record setup/startup separately from U evaluation, U reduction/publication, V evaluation/reduction/publication, longitude construction, inverse identity checks, orbit propagation, residual combination, regularity conversion/checks, serialization and final publication. First test 5_2 and 6_1; do not substitute new diagrams or include cached recovery in fresh-computation timings.

Use the saved replay-subtracted controls above. During an actual candidate experiment, use a warmup and paired unprofiled baseline/candidate trials only as needed to separate the candidate effect from run-to-run drift; report median and range. Profile one candidate/control workload specifically to split unknown substage costs, not to establish another baseline. Keep instrumentation time separate from production time. Time both wall and process CPU; collect child CPU, process RSS/PSS, minor/major faults, context switches, cgroup `memory.peak`/`memory.events`/`cpu.stat`/I/O and EBS queue metrics. If permitted, use native sampling or `perf stat/record` to locate GMP/FLINT/GCD/allocator kernels; distinguish unsupported PMU access from an absence of hotspots.

Capture `lscpu -e`, allowed CPU affinity, `/sys/.../thread_siblings_list`, NUMA topology, container CPU quotas and memory limits. Capture Python/Sage/GMP/FLINT/Singular versions, loaded library paths, build/compiler configuration, image digest and CPU flags. Inspect existing receipt data first. Do not infer NUMA node count from instance size.

### 1. Reduce exact normalization locally before a whole-orbit representation change

**First candidate:** check inverse identities with denominator-cleared polynomial zero sums. `forward` constructs `A * sigma(B)` only to compare it with the identity. For each entry, checking `sum_k A[i,k]*sigma(B[k,j])-delta[i,j] == 0` after exact denominator clearing can avoid constructing/reducing a full rational result. Adapt `aj/ore_arithmetic.polynomial_zero_sum`; do not assume that its current univariate/nested parent is the best representation. Cache the shifted `B[k,j]` once per identity. The first safe variant can reuse normalized products and avoid only sum normalization; the stronger variant must combine raw numerator/denominator pairs before multiplying, otherwise the product GCD has already been paid. Measure these separately. Keep `D` itself exactly constructed for later use.

**Second candidate:** apply the same principle per output of each matvec and to residual accumulation: combine polynomial numerators over a shared denominator and normalize once, rather than once per summand. Compare an LCM denominator with a divide-and-conquer sum of normalized blocks; an LCM/GCD is itself work, so neither policy wins by theorem. Sparse construction of `check.convert` should likewise normalize once and preserve its regularity semantics. These changes have smaller correctness and expression-growth exposure than replacing the entire orbit representation.

**Third, conditional candidate:** represent an entire orbit vector as a polynomial vector times one shared scalar, borrowing the architecture from `annihilation_checks.orbit_rows`. This remains a hypothesis. Test per-step content removal, only known monomial/unit removal, and threshold-triggered content removal; select using measured term counts/degree/bit growth and GCD time. Do not require a general multivariate GCD at every step without evidence that its reduction is worth the cost.

Why that caution is mathematically necessary: `FM` is the nested field Q(M)(t), while a flattened polynomial implementation would work in Q[t,M] or its Laurent localization. Q[t,M] is a UFD, not a PID. The cited decomposition paper's main PID results and Bareiss's determinantal exact divisors do **not** automatically transfer to a semilinear Krylov recurrence. Taking an LCM across all matrix denominators can increase support and cause every entry to inherit factors absent from its own denominator. A global matrix-denominator representation may lose to row-local denominators even if it decreases normalization count.

An explicit invariant for a proposed shared-scalar representation is `v_i=s_i*p_i`. With `H=d*D`, choose a Laurent monomial `m_i` so `q_i=m_i*sigma(p_i)` has polynomial entries. Then `D*sigma(v_i)=[sigma(s_i)/(d*m_i)]*H*q_i`. If content `g_i` is removed from `H*q_i`, multiply the scalar by `g_i`. This proves the transition but does not bound its cost. Every scalar denominator and the existing regularity guards must survive export. Orientation uses the actual sigma from the current action, not the row convention from another module.

For each candidate compare old/new forward matrix, every orbit vector and final zero residual exactly on the saved five-knot suite and randomized reduced rational inputs. Exercise zero entries, negative Laurent powers, nontrivial denominators, poles, both orientations and altered-operator rejection. Record numerator/denominator terms, degrees, coefficient bits, GCD time, allocations and wall time. Publish only after exact source-bound verification; never accept a source-changing cache hit as a speedup.

Stop a candidate after reproducible expression growth or less than 5% end-to-end benefit on 6_1 unless it is explicitly being retained for a measured larger-input crossover. That is an engineering threshold, not a theorem. Keep the old backend as a reference and fallback.

### 2. Parallelize coarse independent algebra tasks with one budget

First try columns of each inverse identity and independent regularity denominators, with cost-aware batching and serial thresholds. Once both inverse inputs exist, the two orientations can share one batch of ten column jobs for 6_1; the current five-column groups are not a mathematical barrier between orientations. Within one orbit step, output rows of matrix-vector multiplication are independent, but each next vector still has a barrier; this is a later experiment for larger ranks. Never distribute single scalar additions across processes.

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

Sequence: (1) use replay-subtracted saved timings and attribute only unknown candidate costs; (2) local denominator-cleared checks/dot products, then conditional shared-scalar prototype; (3) coarse algebra parallelism and byte limits; (4) only then selected native kernels/runtime tuning; (5) controlled 6_2 scaling before any 8_11 claim. Larger-knot experiments require their own authorization/resources. Use exact reduced representative inputs first, not a full expensive run merely to discover a transport bottleneck.

Report separately: single-knot latency, multi-knot throughput, cost per completed certificate, peak memory and recovery latency. Matching the old Mac time is not sufficient: any generic algorithm improvement must be rerun on the Mac too. Closing the hardware-relative gap is not guaranteed, but the code has concrete, testable routes to lower total certification time.
