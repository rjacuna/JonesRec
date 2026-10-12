# Relative peripheral compactness research

The experiments retain the exact input polygons for the zero-linking peripheral curve from `le_geometry.peripheral`, both separate slide closures from `slide_geometry.slide`, the two distinct puncture lines at `(1,1,z)` and `(5,1,z)`, and the explicitly placed core annulus. They do not replace these data by a knot having the same Jones polynomial.

## Proven safe operation

For rational shear `s`, let `H_t(x,y,z)=(x+t*s*(y-1),y,z)` for `0<=t<=1`. Every `H_t` is an orientation-preserving affine homeomorphism (determinant one), fixes both puncture lines pointwise, and gives an ambient isotopy of the infinite punctured slab. The input diagram is compact, so the isotopy can instead be supported in a sufficiently large compact neighborhood with boundary collars as needed; evaluation uses the punctured plane, not a demand that the displayed rectangle stay setwise fixed.

The ribbon framing is pushed through this isotopy. Reprojecting to `(x,z)` with `y` as overcrossing height changes the blackboard framing. The experimental code uses v2's existing correction `(-A^3)^(w_xy-w_xz)` for the fundamental peripheral/slide component. It uses the actual original xy writhe for each input independently. This is not a new assertion that linking number alone determines an arbitrary peripheral ribbon.

`punctured_fusion.compile_morse` additionally perturbs the vertices. Its exact rational separation certificate bounds the displacement after applying the inverse shear, checks nonadjacent segments and both puncture obstacles, and excludes adjacent-edge degeneration/overlap during the linear perturbation. Acceptance of this certificate is required. The core annulus at physical height `1/2` is sheared with the diagram; v2's block-loop certificate explicitly checks its contiguous strand block and that the linear straightening of its vertical sides crosses no strand. Unsupported blocks and rejected certificates are discarded. Thus the shorter instruction stream represents the same framed relative object under the same trusted-input and local-evaluator premises as v2.

For comparison, `tilted_search.py` also searches invertible affine sweep changes `z'=z+h*x+k*(y-1)` while carrying an explicit core circle. These preserve puncture lines setwise, not their finite endpoints pointwise; they are an experiment in relative projection, not an endpoint-fixed isotopy certificate. They increased the measured widths and were not used for the regression or recommendation.

The deterministic candidate score is `(peak_objects, instruction_count, abs(s), s)`. There is no mathematical guarantee that fewer instructions means less total runtime or smaller state sets. Timings and peak states are separately recorded. Search costs are included separately and must be charged if no compiled diagram is reused.

## What is checked exactly

`regression.py` freshly computes promoted v2 Laurent coordinates with R3 iterations 200 and beam width 50. It computes all required U annular colors `0..(p-1)/2` and independent left/right slide colors through the unreduced U degree needed by the trace adapter. It also retains a color-zero slide check if no reduction is needed.

At every node required by v2's certified support bounds, both the default shear-10 moments and candidate moments are computed with generic symbolic A and compared exactly as polynomials in the channel marker. This marker simultaneously carries every core color. Candidate colored moments are then interpolated into full generic coordinate polynomials and compared to fresh Laurent results after the same `xp=x` peripheral specialization used by the trace adapter. This is full coordinate checking on that specialization, not merely three selected nodes and not a claim of equality with independent puncture variables x and xp.

The complete coordinate equality means the existing same SlideReducer and framing correction would produce the identical reduced trace. The experiment does not modify the production adapter and does not assert a new independent proof of the original Lê-polygon-to-peripheral identification.

## Four-plat replacement remains unproved

`skein/cjones.py` and SkeinA's `src/Tangle/Plat.hs` agree on odd continued fractions and braid word `sigma_2^c1 sigma_1^-c2 sigma_2^c3 ...`, with top/bottom caps `(1,2),(3,4)`. SkeinA transports plane-oriented meridian words by the Artin action, walks the knot to obtain an overstrand word at every undercrossing, and subtracts its oriented meridional exponent to obtain a zero-framed group longitude. These data are useful for a candidate, but a group word or a classical character expression is not a generic quantum skein expression. It omits geometric crossing/ribbon data.

For 8_11 the accepted Lê input is b(27,17), equivalent unoriented Schubert denominator 8. The separate Jones four-plat convention b(27,10), as well as its mirror choice, must be calibrated against the stored Jones sequence. A conversion of fractions or agreement of ordinary Jones polynomials does not identify the relative peripheral diagrams.

An implementable certified replacement would carry the following marked ribbon data through an explicit isotopy from the original Lê presentation to a rational-tangle presentation:

1. The two individually labelled puncture arcs, including their meridian disks and chosen endpoint/boundary markings.
2. The attaching curve and the exact two cut locations/closure arcs yielding the independent left and right slides.
3. The actual peripheral push-off ribbon, together with its meridional correction and torus slope; a group longitude alone is insufficient.
4. The core curve encircling both punctures and the placements of every core insertion relative to the other components.
5. A movie of local PL moves, relative Reidemeister moves away from the punctures, or another checkable ambient-isotopy certificate, plus the signed ribbon twist change at each step.

One can then compile that *marked ribbon movie* to a small relative tangle and use the same generic skein evaluator. Neither SnapPy's complement identification nor its peripheral group words supplies this movie automatically. A global isotopy of the closed knot can drag the bridge arcs through the puncture structure; straightening the final closed knot while forgetting those arcs invalidates the desired relative reduction.

Recommendation: retain the safe shear selection as an optional moment-backend improvement only if measured total timings justify it. Do not replace the promoted Laurent backend or claim to have solved the 8_11 state guard using a four-plat conversion. Width did not decrease in the tested certified projections. No 6_3 computation was run, no 8_11 algebraic worker was touched, and no production file/main database was written.

## Certified local PL movie (stronger than a projection change)

`triangle_moves.py` provides a second safe operation. For consecutive vertices `(a,v,b)`, replace the two edges by `(a,b)` only when the closed spanning triangle is disjoint from every remaining polygon edge and every obstacle segment. An adjacent edge may meet it only at its common endpoint. The two puncture lines are tested across the entire z-range of the triangle; every fixed core copy needed by the regression is included as a separate obstacle. Coplanar segment/triangle intersections are clipped against the three closed halfspaces exactly over rational numbers. Degenerate triangles are accepted only when the two old edges have exactly the same union as the new one.

For a nondegenerate accepted triangle, moving `v` linearly to the midpoint of `(a,b)` sweeps an embedded disk disjoint from the rest of the link and the obstacles. This is the elementary PL vertex deletion isotopy; it extends to an ambient isotopy supported in a small neighborhood of that disk, relative to the obstacle set. Carry the ribbon through this isotopy. The resulting xy blackboard ribbon may differ by an integer twist; the exact factor converting the new bracket to the old is `(-A^3)^(w_old-w_new)` for the fundamental moving component. This conversion is essential: for example, several U deletions change xy writhe by one.

Each movie records the original and resulting exact polygons, every removed vertex/index, and every core obstacle. The replay routine checks all geometric predicates again against the evolving polygon. This is a concrete checkable relative isotopy, conditional on the standard elementary PL move theorem and the original embedded input. It still does not yield a four-plat or a new independent proof of the Lê source.

`triangle_regression.py` passes all four small knots for all U colors `0..(p-1)/2` and both independent slides to the same color limit, comparing full generic Laurent coordinate polynomials with x and xp *independent*. Unlike the moment interpolation comparison, this equality does not specialize xp=x. All ordinary core copies needed in the triangular annular-color conversion are obstacles throughout the movie. The old/current framing difference is applied before exact comparison. Each side is a fresh promoted-v2 Laurent evaluation with R3=200, beam=50, max_states=10000 and store=None; final movie receipts are saved only in the isolated append-only Store.

Polygon vertex counts decrease, but that alone does not certify fewer crossings, smaller frontier width or faster contraction. The initial compile-only trial found no smaller Morse widths and occasionally a slightly larger instruction stream. Thus this is a certified geometry simplifier and a useful reusable isotopy receipt, not evidence of a solution to the 8_11 state explosion.

Timing caveat: the moment comparison shares warm local-rule caches and runs the baseline first at each node. The observed moment speed differences are not isolated cold-process speed measurements. Both computations are fresh contractions, and the search overhead is separately charged. The full-coordinate Laurent baseline remains substantially faster than either moment variant on these four examples.
