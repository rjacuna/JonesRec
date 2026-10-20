# Cold 6_2 insertion benchmark

**Result: exact U/V, 193.498 seconds of measured work, 195.09 seconds process
wall time, and 1,047,724,032 bytes peak RSS (999.188 MiB).**

No historical U/V coordinates, moments, boundary tensors, or computed geometry
were reused. No baseline evaluation or AWS operation was run. Saved handle-slide
polynomials remain common algebraic inputs, matching the adjusted baseline's
scope; their evaluation time is excluded from both approaches. Reference U/V
polynomials and matrices are opened only after new outputs have been computed.

The direct degree-nine action is derived algebraically, but its cold initializer
still uses boundary states. This is **not** a solution that obtains the initial
coordinates without the 12,870 states. Unlike the previous cache-assisted trial,
all costs to build those coordinates are included here.

## Construction and cost reduction

Fresh geometry is built for the unreflected slopes 0 and -1. Their identical
outer and annular graphs are shared within this run after an exact canonical
graph comparison. This is common-subexpression sharing of newly constructed
inputs, not reuse of an earlier computation. The final A inversion converts to
the stored mirror-corrected convention.

Both inner tangles and the common outer tangle are evaluated afresh. The direct
nine-state companion is constructed from the fresh geometry's eight exterior
spin-half strands and its nine weight roots, without enumerating the action's
full boundary matrix or fitting coefficients.

The initial coordinates f_0,...,f_8 are then computed from the actual tangles.
`PackedAction` preserves packed shared polynomials between successive annular
steps, avoiding repeated unpacking into Laurent monomials. `GroupedProjection`
assigns each outside matching its vector of closure signatures against the
sixteen inside matchings. States with the same signature have exactly the same
closure polynomial for both U and V. Summing their polynomials before applying
that functional is linearity, not a heuristic polynomial-match assumption.
The 12,870 matching states give 2,313 closure-signature groups.

Two small tests compare packed annular application and grouped projection with
the independently implemented expanded action/Gram pairing on saved small
5_2 tensors. Those are unit checks, not reruns of a baseline benchmark.

| Stage | Seconds |
| --- | ---: |
| Fresh geometry and cut checks | 0.658 |
| Direct action and root verification | 0.033 |
| Fresh inner and outer contractions | 7.821 |
| Eight annular steps | 170.707 |
| Nine projections | 12.739 |
| Generate one additional column per side | 1.158 |
| Twelve generic polynomials and 72 matrix-entry checks | 0.293 |
| Total measured work including saved moment writes | 193.498 |

The supplementary `check_all_moments.py` ran only after the benchmark completed.
It compares **all 18 freshly generated coordinates** against the saved certified
coordinates and passes, in 2.392 seconds. Including this extra audit gives
195.891 seconds of measured work. It is separate from the main process timer.

## Comparison with saved measurements

| Method | Measured work | Peak process RSS |
| --- | ---: | ---: |
| This cold nine-state initializer + U/V checks | 193.498 s | 999.188 MiB |
| Saved four-worker U/V, excluding slide evaluation | 125.311 s | unavailable |
| Saved serial raw-column evaluator | 280.779 s | 501.328 MiB |
| Earlier expanded insertion implementation | 887.741 s | 4.411 GiB |

This cold implementation is **54.4% slower than the saved four-worker baseline**,
31.1% faster than the serial baseline, and 4.59 times faster than the previous
insertion experiment. The serial baseline omits matrix reduction, so that is
not an exactly matched scope. Parallel aggregate peak RAM was not recorded.
The new full initializer computes nine moments per side; the baseline computes
only the six columns per side needed by U/V. That extra initialization is a real
cost of this insertion representation, not excluded from the timing.

Projection is 17.1 times faster than the previous 217.471-second projection.
Annular state propagation now accounts for 88% of measured work. The first six
moments per side existed at 100.186 seconds, but that prefix is not reported as
a complete nine-state initialization or a separately verified U/V benchmark.
The production evaluator is unchanged.

## Artifacts and recovery

The `cold/` directory contains immutable per-moment outputs, generated matrices,
the direct action, geometry certificates, and the final result. The output
writer refuses existing paths. `run.log`, `process.time`, `comparison.json`, and
`all_moments_check.json` preserve the timings and outcomes. Per-moment outputs
allow auditing completed work, but do not include the active boundary frontier;
this short experimental runner does not claim frontier-level restart support.
The frozen source/input archive preserves code and all dependencies/verification
inputs. No old U/V data in that archive was used to generate new coordinates.
