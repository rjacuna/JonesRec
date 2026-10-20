# Cold fully symbolic fusion on 6_2

**Success.** Fresh symbolic fusion computes all nine initial coordinates for
both U and V. All twelve required generic column polynomials and all 72 matrix
entries match exactly. A separate post-run audit confirms all 18 initial
coordinates against the previously certified projected coordinates.

No computed coordinates, channel weights, boundary tensors or evaluations were
reused. No boundary colors were sampled and no interpolation was performed.
There were no baseline reruns or AWS operations.

## Measurement

| Measurement | Result |
| --- | ---: |
| Cold work, including preparation, descent and exact U/V verification | 39.97946 s |
| Fresh process, including Sage startup | 42.24 s |
| Descent from symbolic quantum powers to x,y | 1.36548 s |
| U/V polynomial and matrix verification | 1.00976 s |
| Peak process RSS | 358531072 bytes = 341.922 MiB |
| Peak fusion states, including recoupling intermediates | 1024 |
| Initial coordinates computed | 9 per side |
| Color evaluations / planar matching frontiers | 0 / 0 |

The timer starts before geometry construction and includes both fresh
contractions, recoupling, all channel weights, nine moments per side, output
writes, conversion to x,y, matrix reduction and exact checks. The external
process timer also includes imports and Sage startup. Caches begin empty in
the fresh process; local recoupling coefficients are shared within that run.

The supplemental coordinate audit took 3.62809 seconds in a separate process
(including its module imports inside the measured interval). It reads the
reference only after the cold benchmark has completed. It is not included in
the 39.97946-second U/V benchmark. Including that audit would give 43.60755
seconds of measured work across the two phases.

## Comparison with saved baselines

The saved four-worker U/V interval is 125.31057 s, excluding its 1.46835 s of
fresh slide evaluation. The new result is **3.134x faster** (68.10% less work
elapsed time) against that saved interval. This is one new cold trial, not a
repeated controlled hardware study. Both calculations use the same saved slide
relations for the quotient calculation; neither side is credited with their
computation in this comparison. Saved matrices are used only as verification
references, never as construction inputs.

The new calculation also constructs three extra coordinates per side beyond
the six U/V columns needed by the rank-six matrix. Its extra initialization
cost is included. The saved parallel receipt has no aggregate peak memory
measurement, so no matched parallel memory-saving percentage is claimed.
The saved serial raw-column evaluator took 280.77874 s and omitted matrix
reduction; its comparison is therefore less closely matched.

## Algorithm and conventions

The implementation is the 5_2 symbolic-color engine, copied into this immutable
experiment directory. Colors are affine expressions in generic a,b; finite
fusion sums and signed quantum-factorial ratios are handled symbolically in
Q(A,u,v), where u=A^a and v=A^b. No integer colors are chosen to reconstruct the
answer. Symbolic factorials cancel to finite products before evaluation.
Unsupported unbounded sums, uncancelled generic factorials, and parity or
quadratic-twist ambiguities are errors rather than truncation rules.

Both tangle halves are contracted into fusion trees, then recoupled into the
basis where the four-object block enclosed by the core has a definite color.
The resulting nine channel weights produce moments j=0,...,8 by multiplication
by the exact meridian eigenvalues. Each side has nine nonzero channels.

The boundary characters are

    x=-(A^2*u^2 + A^-2*u^-2),
    y=-(A^2*v^4 + A^-2*v^-4).

Exact Laurent-lattice and Weyl-invariance checks permit algebraic Chebyshev
descent to Q(A)[x,y], without interpolation. The unreflected b(11,7) geometry
uses slopes 0 and -1. Reflecting A -> A^-1 then gives the same marked U/V
convention as the saved certification. Framings are recomputed from geometry
and checked against the saved reference metadata.

The insertion shift is E; Q continues to denote multiplication by the q-power
of the index, with E Q = q Q E. No notation for a shifted sequence is changed.

## Evidence and recovery

`measured/result.json`, `benchmark.log` and `benchmark.time` preserve the run.
`measured/` contains both generic channel weights, all moments, descended
coordinates, and the two matrices. Files are created exclusively; existing
results are not overwritten. `check_coordinates.py` and `coordinate_audit.json`
record the separate comparison of all 18 coordinates. The audit's saved
coordinate reference is not imported by `benchmark.py`.

`comparison.json` identifies the saved baseline scope. The source/input archive
and SHA256 manifest freeze the engine, dependencies, verification inputs and
outputs. This is an experimental benchmark; production defaults are unchanged.
