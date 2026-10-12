# Parallel backend regression on 6_3

The presentation is b(13,5), with rank seven. These tests compare exact
symbolic computations across worker counts; guarded frontiers are partial
calculations, not U matrices or annihilation certificates.

The U0 frontier agrees coefficient by coefficient at layer 34 of 199, with
20,818 states and 118,816 terms. Independent primes also agree with the exact
integer frontier reduced modulo each prime. All seven U-column frontiers
agree with separately computed sequential frontiers; their exact hashes and
stopping layers are recorded in `parallel_63_columns_01a48bc1a1db2bc4.json`.
The crossing counts for core powers 0 through 6 are
199, 233, 263, 297, 327, 359, 391.

| Completed workload | 1 worker | 2 workers | 4 workers |
|---|---:|---:|---:|
| U0 exact frontier to state guard | 1.666 s | 1.561 s | 1.366 s |
| Four symbolic-prime frontiers to state guard | 8.239 s | 4.639 s | 2.694 s |
| Stored-A arithmetic oracle and Wang reconstruction | 3.640 s | 3.935 s | 4.104 s |
| Four exact symbolic moment nodes | 225.126 s | 161.473 s | 127.250 s |

The arithmetic oracle constructs R A + 1 from the actual stored operator,
checks the known quotient and nonzero remainder, and rejects the false zero
remainder. It is an arithmetic regression, not evidence that A annihilates J.
Primes remain symbolic in the skein parameter; these tests do not specialize t.

The full U attempts hit the state guard. Sequential execution stops on its
first guarded column; the parallel collector drains all seven columns and
preserves their checkpoints. Their elapsed times therefore measure different
amounts of work and must not be interpreted as a parallel slowdown. An
additional sequential seven-column comparison took 55.738 s; the guarded
parallel attempt took 28.412 s. These are separate process/cache conditions,
not a controlled full-matrix speed benchmark.

The comparisons establish correct parallel reductions for the tested prefixes.
Parallelism does not reduce the state counts. None of these observations proves
the full 6_3 matrix or stored-A annihilation.

These timings come from sequentially ordered comparisons in one Sage process
and inherit local caches; they are observations of this run rather than fresh
isolated cold-process benchmarks. The symbolic moment batch is four genuine
6_3 pairings at labels (1,0), (1,1), (2,0), (2,1), not full support-bound
interpolation. A separate pivotal-halves check uses (2,1).

The full test driver is `twobridge/test_parallel_63.py`. Completed observations
are appended under `out/parallel_63`; verbose progress is in
`out/test_parallel_63.log`. Existing 8_11 CRT work was preserved throughout.

All completed comparisons passed, including the parallel pivotal halves. The
complete original run receipt is `parallel_63_backend_1aac799b40dc4205.json`.
Its manifest preserves the exact original test driver. The retained driver
now excludes timings from immutable mathematical result slots and rejects
mixed worker failures rather than mistaking them all for state guards.

After these bounded tests, the user instructed that state limits must default
to infinity and that the 6_3 calculation must finish. Production defaults now
use `None` (unlimited), including the CLI and downstream certificate stages.
Explicit finite limits remain available for checkpoint regression tests.
`run_six_three_parallel.py` resumes the seven exact column frontiers in
`out/parallel_63/unbounded.sqlite`, then runs trace calibration and the stored-A
certificate checker. Reuse checks every compiled diagram/order field and
retains original sources and checkpoint provenance; no history is erased.
The original 8_11 worker is preserved. The unlimited run is a computation in
progress, not an already established 6_3 certificate.

Unlimited-default validation: nine existing process/checkpoint tests passed;
three new tests cover unlimited public defaults, immutable timing separation,
mixed failure rejection, and idempotent checkpoint reuse with changed-order
rejection. The four-small-knot U regression passed, including all three moment
methods, exact migration, guard/resumption, symbolic CRT, and idempotence.
Logs: `out/unbounded_defaults_tests.log`, `out/unbounded_resume_tests.log`,
`out/unbounded_small_knot_regression.log`.
