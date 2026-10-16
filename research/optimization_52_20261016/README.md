# Five isolated 5_2 evaluator experiments

All experiments use the same 20 selected assembled diagrams and independently
saved exact Laurent polynomials from
`research/burden_expanded_52_20261015/final.json.gz`. They do not change the
production evaluator, its caches, any stored operator, or any knot diagram
except the explicitly benchmarked crossing-resolution slices.

The experiments are tested separately:

1. Compact boundary keys, direct partner-array transitions, and immutable
   polynomial-pool references. Small winding labels use signed byte lanes;
   arbitrary large labels use checked varints. There is no assumed winding cap.
2. Intern polynomials after factoring out a common Laurent monomial in A, x,
   and y; attach that monomial to the contribution instead.
3. Partition destination states into four buckets. Each bucket is accumulated
   separately by rescanning the source frontier. This saves grouping storage
   but intentionally trades memory for repeated connectivity work.
4. Apply the exact skein relation at a selected crossing, simplify both
   resulting diagrams, and evaluate and sum both branches. No branch is
   discarded, and the entire sum is charged to the experiment.
5. Cache rows of exact open-boundary tangle operators for one, two, or three
   consecutive crossings. Endpoints and winding data are retained. No final
   slide quotient is applied to an open tangle.

`measure.py MODE` evaluates the entire family, checks every output against its
reference, then measures repeated evaluations. All methods return the same
aggregate counter schema; the baseline uses the existing packed step directly
rather than retaining a larger diagnostic trace than its competitors.
Preparation time and the first complete evaluation are recorded separately
from warm repeated evaluations. Cached tangle operator construction is part of
the cold evaluation; warm timings reuse those operators.

Peak process RSS is recorded before a separate tracemalloc pass. The latter
measures Python-tracked allocations during one complete family evaluation,
with the tangle cache empty at its start. It is not whole-process RSS and does
not count preloaded reference data or prepared diagram plans. Scalar final
factor multiplication is included in runtime. Operation counters distinguish
packed applications and template additions; tangle construction is reflected
in cold runtime rather than hidden in the repeated-application counters.

`run_all.py` runs three fresh processes per method, five warm family evaluations
per process, reversing method order in the second round. It is sequential.
Every completed trial is saved before the next begins. `--resume DIRECTORY`
reuses completed trials only if the experimental source hashes agree. Final
results and sources are immutable within that trial directory.

Run:

```sh
/usr/local/bin/sage -python -m unittest discover -s research/optimization_52_20261016 -p test_compact.py -v
/usr/local/bin/sage -python research/optimization_52_20261016/run_all.py
```

No global optimality, large-knot speedup, or new annihilation theorem follows
from these benchmarks. Exact equality preserves the existing 5_2 preparation
inputs; this experiment does not rerun matrix certification.
