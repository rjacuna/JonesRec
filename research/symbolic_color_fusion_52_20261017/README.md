# Fully symbolic fusion colors on 5_2

**Success:** a cold fusion computation gives five generic initial coordinates
for each of U and V, with no boundary-color interpolation and no planar
matching frontier. All ten coordinates match the independently saved projection;
all eight requested columns and all 32 U/V matrix entries match exactly.
No AWS operation, 6_2 computation, or baseline rerun was performed.

## Symbolic labels, not a grid of colors

`generic.py` replaces fixed numerical colors with affine integer labels
alpha*a + beta*b + k. External probe colors remain a,a with total 2b. Every
active label is kept symbolic, and every crossing, cup, cap, and recoupling
acts on these fusion labels directly.

Calculations take place over Q(A,u,v), with u=A^a and v=A^b formal independent
variables. The two eventual boundary characters are

    x = -(A^2*u^2 + A^-2*u^-2),
    y = -(A^2*v^4 + A^-2*v^-4).

They are not specialized to numerical colors. This is a convenient algebraic
extension in which the fusion coefficients can be expressed rationally.

The label inequalities are evaluated in the chamber a >> b >> 1. All sums in
the implemented local rules have a bounded number of terms because the moving
strand is fundamental, or because the complementary block contains only a
fixed number of fundamental strands. Unsupported unbounded summation is an
error, not an implicit truncation. The algorithm does not substitute a large
integer for a or b to choose a finite list of evaluated colors.

Kauffman--Lins coefficients initially contain factorials of affine labels.
They are accumulated as signed formal factorial ratios. Terms with the same
linear part are cancelled before evaluation, leaving finite products of
quantum integers. Every coefficient rejects any uncancelled generic factorial,
parity factor, or unsupported quadratic twist exponent. Thus no arbitrarily
long symbolic factorial is evaluated or fitted.

These manipulations are algebraic versions of the existing integer-color
recoupling formulas. Their rational identities hold throughout the generic
chamber, and hence as rational identities in the formal quantum powers. This
is a Sage exact calculation, not a new Lean formalization.

## Initial coordinates and descent

Both halves of the actual marked peripheral tangle are contracted in fusion
trees. Both vectors are recoupled into the same basis in which the enclosed
four-object block has a definite color d. Their pairing uses the product of
vertex theta norms divided by edge dimensions, normalized by the original
(a,a,2b) boundary pairing. The fundamental core then has eigenvalue

    lambda_d = -(A^(2d+2) + A^(-2d-2)).

The channel weights are computed once, and summing weight_d*lambda_d^j produces
all five initial coordinates, j=0,...,4. The run peaks at 64 fusion states,
including recoupling intermediates, and has five nonzero core channels per side.
It does not construct TL matching states or separately evaluate seed diagrams.

`descent.py` verifies that each result is Laurent in A,u,v, belongs to the
correct exponent lattice, and is invariant under the two Weyl reflections.
It then converts symmetric Laurent powers to Chebyshev polynomials in x and y.
This is exact algebraic descent, not interpolation or fitting to reference
polynomials. The descended coefficients are checked integral.

Reference outputs are opened only after the new coordinates are constructed.
The saved slide relations are used for the common final quotient calculation,
as in the earlier benchmarks. They are not used to construct the fusion
coordinates. All computation caches begin empty in a fresh Sage process;
sharing local recoupling coefficients during that run is allowed.

## Validation

* Three elementary generic F coefficients agree with the existing integer-color
  rules after a test specialization. These are unit checks, not reconstruction
  data and not part of the timed computation.
* An additional bilinear recoupling metric identity is verified fully symbolically,
  without color specialization (`orthogonality_check.json`).
* The eight generic U/V polynomials and 32 matrix entries agree exactly.
* All ten initial coordinates agree with a separately saved annular projection,
  checked only after the cold run. The fifth coordinate is not silently omitted.

## Timings and comparison

Final cold run, including geometry, both contractions, generic channel weights,
five coordinates per side, descent, matrix construction, and exact verification:

| Measurement | Result |
| --- | ---: |
| Measured work including U/V verification | 1.09927 s |
| Fresh process including Sage startup | 2.60 s |
| Descent to x,y | 0.03810 s |
| U/V polynomial and matrix verification | 0.18197 s |
| Peak RSS | 260128768 bytes (248.078 MiB) |
| Peak fusion states | 64 |
| Color evaluations in computation | 0 |

The saved direct evaluator has median work time 0.39197 s, process time 1.98776 s,
and peak RSS 256131072 bytes. The new symbolic fusion run is about **2.80x slower
in work time** on 5_2. It also constructs the extra fifth coordinate for each
side, whereas the direct baseline only needs the first four U/V columns.

The earlier fusion/color-interpolation method took 14.76648 s: this symbolic
method is about **13.4x faster** than that approach. It removes the color grid,
but it has not yet beaten the best direct evaluator on this small knot.

The supplementary symbolic metric check took 0.13143 s and the ten-coordinate
comparison 0.00153 s; these are outside the main benchmark timer. Their inclusion
would not change the performance conclusion. No timing is claimed for 6_2.

## Retained development evidence

`attempt/` holds the first symbolic contraction and its full generic outputs.
`failed_descent/` records a Python/Sage Fraction interoperability error in the
first descent wrapper; it was fixed by explicit numerator/denominator conversion.
`measured_v1/` holds the first successful run (1.12147 s). The final run added
complete intermediate fusion-state counting and retained identical coordinates.
Original logs and receipts were not overwritten. The final `measured/` artifacts
are the results reported above. Production evaluator defaults are unchanged.
