# Literature and industry evidence for the r8i plan

Reviewed 2026-10-17. This companion distinguishes direct implementation evidence, theory applicable under stated assumptions, and hypotheses requiring a targeted experiment. None of these papers predicts a speedup for JonesRec merely from its title. Source dates are publication dates, not web crawler dates.

## Source-to-code decision matrix

| Evidence | Connection to actual code | Consequence / falsifiable test |
|---|---|---|
| Bareiss (1968), fraction-preserving Gaussian elimination | `certify_knot.forward/check` repeatedly normalizes rational coefficients, but does **not** perform Bareiss elimination | Use polynomial identities locally; do not claim Bareiss's exact pivot divisions or bit-complexity bounds for a semilinear orbit |
| Middeke–Jeffrey–Koutschan, common factors in fraction-free decompositions | `annihilation_checks.orbit_rows` removes vector content at each step | Compare content GCD at every step, monomial removal only, and threshold-triggered content removal; record GCD time and support growth |
| Blumofe–Leiserson (1999), work/span and scheduling | Sequential orbit transitions; parallel output rows or inverse columns | Keep dependencies explicit; count work and span rather than requested workers. Do not expect five row tasks to saturate 32 logical CPUs |
| He–Leiserson–Leiserson (2010), burdened span | Per-map pool creation, pickled arguments/results, atomic shard imports | Include startup/transport/import overhead in task size. Reject a pool experiment when overhead cancels algebra saved |
| Dumas–Pernet (2012), finite-field linear algebra; FFLAS-FFPACK | Exact polynomial/rational arithmetic may be reduced modulo primes; current matrices are small | Reserve modular backend for coefficient growth. Include conversion, good-prime selection, reconstruction and exact checking |
| GMP implementation documentation | Packed frontier operations use large Python integers; Sage exact integers also depend on native big-integer implementations | Check current native paths and size distributions before assuming AVX or compiler flags help; Python `int` and Sage `Integer` are not automatically the same kernel |
| FLINT multivariate documentation | Flattened integer polynomial arithmetic could use existing Brown/Zippel GCD and divisibility kernels | Benchmark the actual chosen parent/backend and conversions; do not infer FLINT use from importing Sage |
| CPython multiprocessing documentation | Explicit fork, object pickling, process-private Stores | Avoid large repeated transport; no writable DB/threads across fork; use byte bounds and stable per-job identities |
| Intel top-down/NUMA guidance | CPU busy time cannot distinguish arithmetic from memory stalls | Pin only after observing topology and contention; measure total candidate time and faults, not just a CPU utilization percentage |
| SQLite backup/WAL docs | Immutable facts still live in WAL before checkpoint | Export a consistent backup or quiesced generation; never assume main `.sqlite` alone includes current committed work |
| Daly (2006), checkpoint interval | Current frontier work grows by layer; cloud stop deadline is known | Use measured checkpoint cost and bounded redo time; do not transplant a Poisson-failure optimum into deterministic user-stop scheduling |

## 1. Exact algebra: what transfers, and what does not

[Bareiss, “Sylvester's Identity and Multistep Integer-Preserving Gaussian Elimination” (1968)](https://www.ams.org/mcom/1968-22-103/S0025-5718-1968-0226829-0/S0025-5718-1968-0226829-0.pdf) proves an elimination structure in which divisions are exact and intermediate growth is controlled. It supports avoiding unnecessary fractions, not a theorem that clearing every denominator and taking arbitrary vector GCDs improves any recurrence.

[Middeke, Jeffrey and Koutschan, “Common Factors in Fraction-Free Matrix Decompositions”](https://arxiv.org/pdf/2005.12380) distinguishes systematic and data-dependent common factors and explicitly discusses both expression growth and the expense of repeated GCD removal. Its decomposition results have specific algebraic hypotheses. JonesRec's flattened bivariate polynomial ring is not a PID; its semilinear recurrence has no immediately inherited determinantal divisor sequence.

**Concrete derivation:** replacing `sum(a_k*b_k)` by one cleared-denominator polynomial sum changes normalization placement, not the mathematical statement. This is easiest to test first in inverse checking, where only zero/nonzero is needed. For orbit production, retaining normalized outputs once per dot product bounds the change in representation more conservatively than clearing all matrix denominators at once. Whole-row primitive content is a later, separately measured policy. This recommendation follows the code's usage of the result, not merely analogy to elimination.

**Reject:** unconditional `reduce=False` on results of arbitrary additions; reduced input assumptions in `ore_arithmetic` are real. A known field automorphism preserves coprimality of a numerator/denominator pair, but adding fractions does not. Keep normalization at documented boundaries.

## 2. Parallelism: useful granularity and a hard span

[Blumofe and Leiserson, “Scheduling Multithreaded Computations by Work Stealing” (JACM 1999)](https://www.cs.utexas.edu/~venkatar/sys_perf_analysis/ws_theory.pdf) gives expected `T1/P + O(T_infinity)` scheduling time for its fully strict computations and scheduler. JonesRec uses a Python process executor, not that runtime. The universally relevant part is the lower bounds from total work and dependent critical path; the theorem does not erase serialization, task startup or big-integer bit complexity.

[He, Leiserson and Leiserson, “The Cilkview Scalability Analyzer” (SPAA 2010)](https://www.csd.uwo.ca/~mmorenom/CS433-CS9624/Resources/p145-he.pdf) models task migration overhead in a burdened DAG. Its particular instruction-count calibration is not appropriate for Python IPC. Derive JonesRec's burden from measured pickle/dispatch/import cost instead.

**Concrete derivation:** 6_1 has rank five and operator order five, so its current recurrence provides five dependent matvec transitions and five independent output rows within each. The inverse test offers five columns in each of two orientations. Scheduling 32 processes for a single such batch cannot expose 32-way work. A useful coarsening candidate is one inverse column per work item; a bad candidate is one scalar multiply per item. Compare each against current serial execution including data transport. Reuse the already-shifted matrix within an identity rather than asking every row worker to repeat substitution.

For larger prepared diagrams, process item weights should use estimated packed coefficient volume/degree as well as diagram width; a heavy tail makes equal numbers of slides per worker unbalanced. Stable job IDs must remain tied to mathematical input/source, while the scheduler can group several small jobs into a batch. No need to adopt a new distributed scheduler merely to do this on one VM.

## 3. Modular exact arithmetic: practical evidence, limited applicability

[Dumas and Pernet, “Computational Linear Algebra over Finite Fields” (2012)](https://arxiv.org/pdf/1204.3735) reviews arithmetic representations and implementations for finite-field linear algebra. [FFLAS-FFPACK's project description](https://linalg.org/linbox/fflas-ffpack/) documents BLAS-like finite-field kernels and dense matrix algorithms. The important change is arithmetic representation and kernel granularity, not the word “parallel.” Dense numerical matrix performance does not transfer directly to five-by-five matrices of growing rational functions.

**Conditional path:** keep symbolic parameters, compute over independent good primes, reconstruct a candidate, and verify exactly. Or prove a coefficient-height bound and exhaust enough moduli to establish the integer identity. The existing `annihilation_orbit_crt.py` already uses the candidate-plus-exact-check pattern but consumes previously saved orbits. It is evidence of compatible infrastructure, not evidence that it accelerates current orbit production.

[Dumas, Kaltofen and Thomé, Krylov-sequence certificates (2015)](https://arxiv.org/abs/1507.01083) and [Dumas and Kaltofen, essentially optimal interactive certificates (2014)](https://arxiv.org/abs/1401.4567) show why verification can be cheaper than original computation, but the randomized/interactive assumptions are material. **Reject** replacing an exact annihilation check with a handful of random specializations and calling it the same certificate.

## 4. Xeon and native libraries: test actual dispatch, not marketing

[GMP's build options](https://gmplib.org/manual/Build-Options) document runtime-dispatched x86 fat binaries and distinguish assembly-enabled from generic builds. [Its multiplication algorithm documentation](https://gmplib.org/manual/Multiplication-Algorithms) describes size-dependent algorithm selection. A large-integer shift/add workload can be limited by different mechanisms than polynomial GCD; one universal `-march=native` or SIMD recommendation is not evidence-based.

[FLINT's `fmpz_mpoly` documentation](https://flintlib.org/doc/fmpz_mpoly.html) exposes several multivariate GCD algorithms and exact divisibility operations. **Test:** after identifying hot calls, determine whether a flattened polynomial parent can exploit those implementations with fewer conversions than the existing nested field. Count conversions and validate that the new normal form represents precisely the same rational function. Existing installed library versions and backends must be recorded; the current web manual is not a claim about what the AMI contains.

[Intel's top-down analysis guide](https://www.intel.com/content/www/us/en/docs/vtune-profiler/cookbook/2024-0/top-down-microarchitecture-analysis-method.html) separates front-end, speculation, core and memory limitations. [Intel's multithreading guide](https://www.intel.com/content/www/us/en/developer/articles/guide/guide-for-developing-multithreaded-applications.html) treats allocation, bandwidth, locality and false sharing as separate issues. JonesRec's processes do not share a mutable frontier, so false-sharing fixes are not a current first-priority hypothesis. Allocator overhead, COW page faults and replicated read-mostly objects remain plausible. Pinning on observed physical cores is a controlled experiment, not an automatic optimization; SMT can either help latency hiding or contend for execution/cache resources.

## 5. Serialization and recoverability: preserve the successful architecture

[CPython's multiprocessing guidelines](https://docs.python.org/3.14/library/multiprocessing.html) recommend avoiding large interprocess data movements and explain process serialization/fork constraints. JonesRec already has independent write shards. Retaining that architecture, but sending compact IDs/receipts when data already resides in a verified shard, is less invasive than shared mutable Python objects. `pickle` protocol changes do not make dictionaries or arbitrary-precision Sage objects magically zero-copy. Out-of-band buffers require an appropriate buffer representation and explicit support; benchmark only after that representation exists.

[SQLite WAL documentation](https://www.sqlite.org/wal.html) and [online backup API](https://www.sqlite.org/backup.html) support consistent live snapshots without dropping committed WAL data. Use immutable snapshot generations for upload; keep publication-last and hash verification. Higher storage throughput cannot accelerate an already CPU-dominated rational normalization call.

[Daly, “A higher order estimate of the optimum checkpoint interval for restart dumps” (2006)](https://graal.ens-lyon.fr/~abenoit/CR02/papers/daly.pdf) analyzes a Poisson failure model. JonesRec's scheduled deadline is different. For a checkpoint costing C seconds and compute interval tau, overhead is roughly `C/(tau+C)` and redo is bounded by tau under timely checkpoint completion. Choose tau from measured layer costs and required recoverable work, with an explicit final-sync reserve. An exponential frontier makes a fixed count of crossings a poor proxy for either seconds or bytes. Keep correctness checkpoints mandatory; tune the cadence of additional recoverability checkpoints.

## Research gaps and decisions

No literature establishes the actual AMI's GMP dispatch, NUMA topology, native-call profile, optimal worker count for larger knots, fraction-free orbit crossover, or full 8_11 feasibility. Those need targeted measurements tied to a candidate. The strongest currently justified order is: local denominator-cleared checks and sums; sparse conversion; coarse independent algebra jobs with byte-bounded transport; conditional shared-scalar orbit; only then modular or native-kernel work when support growth/profile evidence warrants it.
