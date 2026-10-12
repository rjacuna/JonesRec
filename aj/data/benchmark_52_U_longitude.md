# 5_2: U-only versus full oriented longitude

This repeats the 4_1 comparison for b(7,5), rank four, with the promoted
Laurent evaluator (r3=200, beam=50), one CPU worker, and no state limit.

| Construction | Matrix shape | Peripheral diagrams | Slide diagrams | Total diagrams | Mean wall time | Mean CPU time |
|---|---|---:|---:|---:|---:|---:|
| U only | 4 x 4 | 4 | 12 | 16 | 2.866 s | 2.776 s |
| Full oriented longitude | 4 x 4 | 8 | 12 | 20 | 4.526 s | 4.391 s |

The full construction took 1.58 times the wall time. Both variants reach
unreduced y-degree nine and require six independently evaluated slide rows
per side. Full construction adds four V evaluations (mean 1.490 s), their
reduction/framing, and oriented longitude assembly (mean 0.096 s).
U-column evaluation averaged 1.663 s in U-only cases and 1.669 s in full cases.

Every U,V and longitude matrix agrees exactly with the existing 5_2 receipt.
The geometric pre-mirror matrices are compared against that receipt's
`geometric_skein_D` and `geometric_skein_inverse`, using the original b(7,5)
framing conventions (U and V both -3). They are not compared to its separately
mirror-transported stored-Jones conventions. Both semilinear inverse identities
are recomputed and pass. No stored Jones/cyclotomic operator is used.

Exact checks are outside the construction totals: U reference comparison
averaged 0.0122 s; full reference comparisons and both inverse identities
averaged 2.1969 s. This does not claim a new Jones annihilation certificate.
The U matrices agree across all four runs as well as with the archived matrix.

Four fresh Sage processes and fresh databases were used in U, full, full, U
order. Construction totals include geometric compilation, evaluator checkpoint
writes, slide reduction, framing, and longitude assembly; imports and source
archival are excluded. Local rule caches warm inside each process. Existing
6_3 and 8_11 jobs remained running and the machine was under memory pressure.
The measurements are not quiet-machine timing guarantees or estimates for
8_11. Compared with 4_1 (1.43 times), the savings are somewhat larger here.

Driver: `aj/bench/benchmark_52_U_longitude.sage`, using `sage -python`.
Its complete source is separately hashed and archived. The .sage suffix does
not change the broad Python manifests of unrelated running producers.
Mathematical bindings exclude timings; observations append without rewriting
history. Fresh runs require an explicit unused label.

Summary: `benchmark_52_U_longitude_92dbeed4998c5795.json`, which includes and
references all four case receipts, source snapshots, and exact matrices.
Raw databases/logs: `out/benchmark_52_U_longitude/first-exact-*`.
