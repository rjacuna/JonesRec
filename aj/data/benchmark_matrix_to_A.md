# Certification from existing U and longitude matrices

This benchmark loads the archived matrices for 4_1 and 5_2 and times the
remaining work through an exact certificate for the actual stored A operator.
No U, V, slide relation, or longitude matrix is recomputed. Matrix-generation
entry points are blocked and each completed receipt records zero calls.

| Knot | U to certified stored A, wall | Longitude to certified stored A, wall | U / longitude | U CPU | Longitude CPU |
|---|---:|---:|---:|---:|---:|
| 4_1 | 3.445 s | 0.410 s | 8.40 | 3.050 s | 0.384 s |
| 5_2 | 391.393 s | 1.847 s | 211.91 | 383.098 s | 1.771 s |

All four exact certificates passed. The U residual multipliers have orders
8 and 14 respectively, and the final Jones residual multipliers have orders
0 and 2. The 5_2 U reconstruction required three symbolic prime images.
The longitude normalization, empty-orbit identity, and all-color regularity
checks took respectively 0.061/0.221/0.090 seconds for 4_1 and
0.079/1.115/0.277 seconds for 5_2. Totals also include coefficient conversion,
certificate persistence, and orchestration within the timed region.

The U route converts the archived matrix to the inverse-Habiro trace system,
checks handedness against an independently evaluated ordinary Jones
polynomial, discovers the residual dependence from scratch, reconstructs its
left multiplier by symbolic-parameter CRT/Wang, and runs the exact checker.
The checker includes orbit replay, all-index regularity, actual initial
residuals, Habiro transport and endpoint identities, known-divisor Ore
division by stored A, and the final residual induction. No historical
certificate or orbit witness is reused.

The longitude route normalizes the supplied oriented action to forward Jones
shifts, converts the actual stored A coefficients with the required index
shift, and checks A applied to the empty skein exactly. It also certifies
coefficient regularity at every positive color. It uses neither a search for
a peripheral generator nor a factorization. For 5_2 the archived action is
already transported to the stored Jones handedness; its raw U is transported
separately on the U route.

These are different algorithms for the same requested annihilation result.
The timing comparison is between their current implementations, not a lower
bound on all possible U-based algorithms. The geometric identification of
each input matrix remains an explicit input assumption. These certificates
do not prove minimality and are not Lean proofs.

Each case uses a fresh Sage process and a fresh append-only certificate
database, with one CPU worker. Timings include all post-loaded-matrix work
and exact checks; imports and source archival are excluded. The existing
6_3 and 8_11 jobs remain running, so these are single observations under
concurrent load, not quiet-machine timing estimates.

Driver: `aj/bench/benchmark_matrix_to_A.sage`. Run with
`PYTHONPATH=twobridge sage -python aj/bench/benchmark_matrix_to_A.sage --label UNUSED_LABEL`.
The driver refuses to overwrite an existing run. Its complete source is
separately hashed and archived, as are operator revisions, matrix receipts,
and dependency manifests. Timing observations append separately from
mathematical facts. Logs/databases are under
`out/benchmark_matrix_to_A/first-exact-*`.

The complete summary is `benchmark_matrix_to_A_3eafc7219f929849.json`.
It includes the source snapshots and complete certificates, and references
the four separate immutable case receipts. Its exact-check flags and zero
matrix-generation count were checked after completion.
