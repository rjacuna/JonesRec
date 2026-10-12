# Figure-eight: U-only versus full oriented longitude

The exact benchmark uses b(5,3), rank three, the promoted Laurent evaluator
(r3=200, beam=50), and no state limit. Both variants reconstruct all coordinates
from independently compiled geometric diagrams and independently evaluated
slide rows. Neither variant reads a stored Jones/cyclotomic recurrence.

| Construction | Matrix shape | Peripheral diagrams | Slide diagrams | Total diagrams | Mean wall time | Mean CPU time |
|---|---|---:|---:|---:|---:|---:|
| U only | 3 x 3 | 3 | 8 | 11 | 1.054 s | 0.929 s |
| Full oriented longitude | 3 x 3 | 6 | 8 | 14 | 1.511 s | 1.446 s |

The full construction took 1.43 times the wall time in this test. Both have
maximum unreduced y-degree six and require four separately evaluated slide
rows per side. The extra work is the three V columns, reduction/framing of V,
and combination of U,V into the oriented longitude. V took 0.441–0.474 seconds;
the final oriented combination took 0.044–0.056 seconds.

Every reduced U,V and oriented longitude agrees exactly with the existing
independent figure-eight matrix receipt. The full longitude and its inverse
also pass both semilinear inverse identities. Exact checks were timed
separately: U reference comparison averaged 0.0066 seconds; full reference
comparisons and the two inverse identities averaged 0.6862 seconds. They are
excluded from the construction totals above. No actual-J annihilation proof
is claimed by this benchmark.

Four fresh Sage processes and fresh databases were used, with execution order
U, full, full, U. Imports/source archival and postconstruction exact checks are
excluded. Geometric compilation, evaluator checkpoint writes, slide reduction,
framing, and longitude assembly are included. Local rule caches warm within
each process; no previous diagram outputs are reused. The existing 6_3 and
8_11 computations stayed running, so these are timings under concurrent load
and memory pressure, not a quiet-machine performance guarantee. This small
experiment does not justify extrapolating the factor to 8_11.

Driver: `aj/bench/benchmark_41_U_longitude.sage`, invoked using `sage -python`.
The suffix avoids changing the broad *.py manifests of running producers;
the benchmark explicitly archives and binds its own complete source.
Mathematical facts exclude durations; durations are append-only observations.
An explicit new label is required for another fresh benchmark, preserving all
previous files. Each case binds its full dependency manifest and reference.

Summary receipt: `benchmark_41_U_longitude_45363f849378cce6.json`.
Case receipts and source snapshots are referenced and included in that summary.
Raw logs/databases are under `out/benchmark_41_U_longitude/first-exact-*`.
