# A narrower peripheral presentation for 6_2

Changing the two-bridge presentation from b(11,3) to the mirror-corrected b(11,7) lowers the measured maximum crossing-graph edge cut from 34 to 18 across the complete geometrically bounded input family checked here. All 32 corresponding diagram widths strictly improve. No U or V coefficient, matrix, or slide relation was evaluated.

The metric is the maximum number of graph edges between processed and unprocessed crossings in the saved contraction order. Both families use the existing compiler with R3 iterations 200 and beam width 50. These are explicit upper bounds from available orders, not proofs of the minimum width over all orders or projections. This is an alternative handlebody presentation of the same knot exterior; the new core basis and slides need not have the old coordinates.

## Width measurements

| Input family | Core powers checked | Original maximum cut | New maximum cut |
|---|---|---|---|
| U peripheral insertion | 0 through 5 | 34 | 18 |
| V peripheral insertion | 0 through 5 | 34 | 18 |
| Left slide closure | 0 through 9 | 24 | 10 |
| Right slide closure | 0 through 9 | 26 | 10 |

For the peripheral curves without a core insertion, the cut drops from 22 to 16. The U vacuum diagram has 170 crossings after the existing simplification in the original presentation and 87 in the new one. Its fifth-core column goes from cut 34 to 18. Both presentations use the same six-element skein basis because the Schubert numerator remains 11.

The number of slide diagrams was selected without computing U. The exact geometric cut witnesses give an unreduced y-degree bound of 15 across the six U and V columns. Under the existing triangular slide construction, rows of degrees 6 through 15 require independently placed core powers 0 through 9 for both slide closures. Thus the comparison includes the entire family allowed by that bound, rather than choosing a slide cutoff from sampled coefficients.

Before changing presentation, 64 seeded marked R1/R2/R3 searches of the original U vacuum graph did not lower its measured cut below 22. That unsuccessful search was compilation only. The successful change is the alternative two-bridge construction, not a claim that another ordering alone solved the original graph.

## Handedness and peripheral slope correction

SnapPy identifies the original source diagram as the two-bridge pair (3,11). The alternative denominator satisfies 3 times 7 = -1 modulo 11, so the mirror must be handled explicitly. The actual Lê polygon diagrams were projected, simplified as closed knots, and compared using verified oriented link signatures.

The unreflected b(11,7) is the mirror of the original. Reflecting its coordinates by (x,y,z) to (x,y,1-z) gives the same oriented link signature as the original Lê knot polygon. This reflection is applied to both peripheral polygons and both slide polygons. The core circles lie at z=1/2 and are preserved by the reflection.

The input V is constructed with slope -1 before reflection, so its final linking number is +1. U has final linking number zero. Both linking numbers were checked against the reflected knot polygon. Individual exact polygon separation certificates also pass. The actual reflected polygon was independently sent through the closed-knot identification, rather than assuming that changing a sign in the parameter alone was sufficient.

This provides a new geometric input construction under the same Lê-polygon identification premises as the existing backend. It does not establish equality of old and new coordinate matrices, nor does it certify any stored annihilator. In particular, the reflected coordinates already implement the mirror change; they must not be mirrored a second time merely because the denominator is 7.

## PLink to SnapPy works

The integer-grid diagram was loaded into the headless PLink LinkManager, exported as an actual SnapPea link projection file, and read back by SnapPy. This was done both for a six-crossing grid drawing of the closed knot and for the actual 87-crossing narrowed U vacuum graph. Both round trips succeeded.

The narrowed peripheral grid reconstructs a five-tetrahedron knot exterior. Its verified oriented link signature equals that of the original Lê source knot. Its returned group presentation has generators a,b, relation `abbbaBBAbbaabbABB`, and peripheral pair:

* Meridian: `AB`.
* Longitude: `bbbaBBAAABBabbbababababa`.

These words use SnapPy's generators for the new triangulation. They are not substituted for the original generators by name.

The user's proposed passage from a new PLink diagram to a manifold and fresh peripheral data is therefore operational. It does not require a movie back to the old projection if the new geometric construction is independently identified with the intended marked exterior. [SnapPy's PLink workflow](https://snappy.computop.org/plink.html).

The remaining distinction is between boundary data and handlebody presentation data. SnapPy returns the exterior and meridian/longitude data. In the current evaluator, `le_geometry.py` constructs the peripheral ribbon and core setting, while `slide_geometry.py` supplies the attaching-curve closures. Here those are rebuilt for the new two-bridge presentation, with the reflection and slope correction above. They are not inferred from the peripheral words alone.

The PLink file contains a closed link diagram. Relative winding labels, simplification framing factors, the core placement and the slide polygons are retained in the sidecar and complete family receipt. A bare closed-knot PLink export does not preserve that extra evaluator data. Also, the saved contraction order determines the measured cut; an arbitrary horizontal sweep of the exported grid need not have that same width.

## Verification and artifacts

All 64 compiled graph/order witnesses were checked by an independent boundary-toggle cut computation. Every graph has the expected four ports per crossing, reverse edge winding consistency and a valid crossing permutation. The four largest new input cases were freshly recompiled from their saved polygons and matched their edge, loop, framing-factor and ordering data. Evaluation entry points are disabled in the search scripts.

* [Comparison and all 32 width pairs](comparison.json).
* [Complete source polygons, cut witnesses, graph specifications and orders](presentation_family.json.gz). This is a lossless compressed JSON receipt; its uncompressed hash is in the comparison file.
* [Width verification](width_verification.json).
* [Oriented presentation identification](presentation_identity.json).
* [Actual narrowed peripheral grid for PLink](6_2_narrow_U_vacuum.lnk).
* [Relative graph and framing sidecar with SnapPy peripheral data](narrow_U_grid_sidecar.json).
* [Closed-knot PLink round-trip receipt](plink_roundtrip.json).
* [Initial compilation-only search](search_U_0_64_200_50.json).

The scripts use `/usr/local/bin/sage -python`, which loads the existing SnapPy installation. No production evaluator, database or running computation was modified. The width reduction is a structural result; its effect on contraction time, coefficient growth and annihilation certification remains unmeasured.
