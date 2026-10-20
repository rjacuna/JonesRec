# Direct symbolic annular insertion on 5_2

Result: exact construction succeeds, but this implementation does not beat the
saved optimized direct evaluator. No AWS operation or 6_2 evaluation was run.
The baseline was read from its existing three-run benchmark, not recomputed.

| Measurement | Saved direct evaluator | New annular action |
| --- | ---: | ---: |
| Process wall time, including startup and verification | 1.988 s median | 6.510 s |
| Reported work interval including verification | 0.392 s median | 6.053 s |
| Peak process RSS | 244.266 MiB maximum | 256.203 MiB |

This is one new measured execution, not a repeated timing study. New timing
includes incremental artifact writes and imports deferred into the matrix
verification stage (3.348 s). Process wall time accounts for all imports in
both methods. It is therefore the cleaner end-to-end comparison. No CPU-only
or warmed-Sage speedup is inferred from these numbers.

## Construction and mathematical scope

Let R_U and R_V be the symbolic inner-tangle states, and let L_U and L_V be
closure against the respective outer tangles. Then P_side,j = L_side T^j R_side.
All coefficients stay in the integral Laurent polynomial ring in A, with x,y
symbolic; xprime is identified with x as in the current evaluator.

The cuts are two nested quadrilaterals around the standard core, separated by
1/10000 on each side. Rational geometry checks exclude peripheral vertices and
self crossings in the collar. Corresponding transverse intersections lie on
the same peripheral segment. The affine strand height stays strictly on the
same side of the core's height throughout each collar segment; the measured
height gaps are +/-999/2000. Radial identifications have zero winding. Thus
parallel core copies are isotopic to serial copies of this same annular tangle,
without changing peripheral crossings or framing.

Each cut has eight strands. The annular tangle has eight crossings, independent
of j, and its skein expansion has 256 boundary diagrams. Inner and outer pieces
are contracted once for each side. The annular graphs for U and V are identical
after relabeling their internal vertices, so there is one shared T, not one
operator per power or per side. Its action is defined by gluing boundary arcs,
adding oriented winding labels, and evaluating closed simple loops with the
existing Kauffman bracket rules. This is bilinear and preserves exact integral
coefficients. Identity-annulus, contractible-loop, and essential-loop tests
check the gluing implementation independently of knot references.

The implementation materializes T's images lazily for topology states reached
by the requested powers, and reuses those exact transition images. It does not
recognize equal polynomials or interpolate sampled boundary colors. It compiles
346 images (88,576 annular diagram/state compositions) across both sides.
This is not a minimal representation or a proof of finite state closure at all
higher powers. For these requested columns, frontier counts after successive
insertions are 303, 331, 344, 346.

After generating all eight target polynomials, the runner opens the reference
polynomials and checks exact equality. It then uses the same saved handle-slide
rows and framing convention as the baseline, builds U and V, and checks all 32
entries over the exact coefficient field. This does not assume that insertion
descends to the handle-slide quotient. It also does not run annihilation or
claim a new end-to-end formal proof.

## Evidence and reuse

- `comparison.json`: comparison and limitations.
- `measured/result.json`: stages, geometry certificates, source hashes.
- `measured/U_matrix.json`, `measured/V_matrix.json`: exact generated matrices.
- `measured_artifacts.zip`: inner/outer states, annular kernel, transition images,
  intermediate frontiers, all eight generated polynomials, and matrix outputs.
- `sources_and_inputs.zip`, `source_manifest.json`: frozen local dependencies,
  exact inputs, saved baseline, and reference matrices.
- `measured.log`, `measured_process.time`: original timing evidence.

`run.py` refuses to overwrite existing artifacts. Run only in a fresh output
workspace if a future explicitly authorized benchmark is required.

The result motivates compressing the reachable/observable boundary action
before application: sharing exists, but the current 346-state representation
and its gluing cost exceed direct contraction for this small knot.
