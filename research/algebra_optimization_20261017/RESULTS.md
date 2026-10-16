# Results

Five measured comparisons (trials 1–5), alternating the order of baseline and
candidate, from saved matrices. Baseline `16b7d7c7` uses one process; candidate
uses four for independent checks. Times are medians of **longitude construction
and inverse checks plus annihilation/regularity**, with neither diagram
construction nor optional replay. The certificate outputs compare exactly,
including forward matrices, calibration, residual, coefficient list and all
regularity witnesses. Each check writes a fresh temporary store.

| Knot | Baseline seconds | Candidate seconds | Speedup |
|---|---:|---:|---:|
| 4_1 | 0.213 | 0.145 | 1.47× |
| 5_1 | 0.345 | 0.270 | 1.28× |
| 5_2 | 0.775 | 0.510 | 1.52× |
| 6_1 | 1.656 | 1.009 | 1.64× |
| 6_2 | 6.830 | 4.237 | 1.61× |

The first knot, 3_1, exposes Sage's first-use initialization and pool startup
cost rather than a reliable sub-100ms comparison. The final implementation
keeps rank-two checks serial. No trefoil speedup is claimed. Trial0 overlapped
integration work and is excluded. Final source-only cleanup/version changes do
not alter the measured arithmetic; source hashes in individual receipts identify
the measured checkout. The final rank-two serial policy is also exercised in
the 16-worker validation, not in the four-worker trials.

One 16-worker comparison also passed all six knots; its 6_2 candidate algebra
completed in 4.107 s. This is not enough evidence to prefer 16 over four workers.
The pilot with one worker already improved 5_2 and 6_1; most gain comes from
representation/substitution, not from more processes. A separate serial 6_2
comparison also passed: 6.879 s baseline versus 4.757 s candidate (1.45×).

Fresh full frozen U/V runs for 3_1, 4_1, 5_1, 5_2, and 6_1 passed matrix
reference equality, forward reference equality and annihilation, with U
publication before V and `independent_replay=false`. These were integration
checks, not controlled end-to-end timing comparisons. Their full stores remain
in `out/algebra_optimization_20261017/fresh_ladder`.

6_2 used its existing saved U/V matrices and certificate inputs. Its 32 diagrams
were not recomputed; this test exercises the algebra changed by this patch.
Do not compare these times to the historical 102.7-second combined check/replay
measurement, which used older arithmetic and included replay.

The targeted suite passes 24 tests, including randomized rational dot-product
identities, deliberate false identities, both semilinear signs, cross-worker
exact agreement, altered-operator rejection, process/checkpoint recovery and
the replay/U-publication defaults. A separate frozen benchmark regression
checks default/no-replay and explicit replay behavior.

No whole-orbit common denominator/GCD policy, modular backend, native kernel,
S3 behavior or remote machine was changed. Unsuccessful dot-product/residual
experiments are retained as pilot receipts and are not enabled in production.
