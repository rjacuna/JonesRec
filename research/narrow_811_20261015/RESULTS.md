For **8_11**, changing from Lê’s b(27,17) construction to the mirror-corrected b(27,19) construction gives explicit contraction plans of width **34 for every required U/V input** and **18 for every required slide input**. All 80 inputs are covered. This is a width reduction, not a certified minimum for the marked peripheral calculation.

Separately, the **closed knot has a certified width-minimizing projection of width 4**. Its eight-crossing integer-grid drawing is [8_11_width4.svg](8_11_width4.svg), with the actual [PLink file](8_11_width4.lnk). It fits lattice coordinates 1..7 by 1..6; the sidecar includes a closed 40-step walk whose steps all have taxicab length one. Width here is the peak crossing-graph edge cut in the saved crossing order. It is not the number of intersections with an arbitrary horizontal line through the grid.

The distinction matters: the width-4 closed projection does not carry the selected handlebody punctures, core basis or attaching slides. It does not give width 4 for U or V. A certified minimum for the marked family remains open.

The measured endpoint comparisons, using R3 iterations 200 and beam width 50 in both presentations, are:

| Diagram | Core power | Old b(27,17) saved width | New b(27,19) saved width |
| --- | ---: | ---: | ---: |
| U | 0 | 40 | 32 |
| U | 13 | 42 | 34 |
| V | 0 | 40 | 32 |
| V | 13 | 42 | 34 |
| Left slide | 0 | 20 | 16 |
| Left slide | 13 | 50 | 18 |
| Right slide | 0 | 22 | 16 |
| Right slide | 13 | 22 | 18 |

These compare available orders, not the true cutwidths of the old or new graphs. In particular, the old slide width 50 may reflect a poor order. The original complete family was not scanned, so 50 is not claimed to be its maximum or minimum. [pilot.json.gz](pilot.json.gz) retains all 16 endpoint diagrams, orders and exact winding labels.

The alternative presentation is not just a replacement closed-knot diagram. The peripheral and both attaching-slide polygons were independently rebuilt from b(27,19), and the ordinary annular cores were inserted explicitly. The unreflected candidate has the opposite handedness. Reflection (x,y,z) -> (x,y,1-z) was applied to all peripheral and slide polygons. V was built with input slope -1 before reflection, giving final linking +1; U has final linking 0. SnapPy’s verified oriented link signature agrees with the original Lê knot polygon. Exact separation certificates validate the projection perturbations. See [candidate_identity.json](candidate_identity.json).

The rank is 14. Geometric cut witnesses bound the unreduced y-degree by 26+j for a peripheral input with j cores. Consequently U/V powers 0..13 have degree at most 39, and the existing triangular slide construction requires independent slide closures with powers 0..25. That gives 28 peripheral inputs and 52 slide inputs. No relation was obtained by multiplying an already evaluated slide relation.

A useful new planning method emerged during the scan. Independent beam searches sometimes chose very poor orders: the new left-slide power 11 was assigned width 44, even though power 13 had an order of width 18. The independently compiled slide families had maximum saved widths 44 and 24. Those numbers do not establish intrinsic obstructions.

Instead, compile the largest required power once for each family, then erase selected whole parallel core components and smooth their crossings. This produces explicit diagrams for every smaller power. The following checks justify that restriction:

* An exact height-1/2 collar check shows that all 25 possible core copies are parallel in a collar disjoint from each peripheral/slide polygon, with margins absorbing the deterministic horizontal perturbations. Any selected j copies can therefore be moved to the standard j-copy basis inside that collar.
* The source graph has exactly one peripheral/slide component and the expected number of core components. Every core has winding ±(1,1) and no self-crossings; there are no crossings between core components. No core disappears into a scalar loop factor.
* Deleting a core is deletion of an actual link component. It is compatible with the prior Reidemeister isotopies. Since the input cores have no self-crossings and R3/R2 introduce none, their deletion changes no R1 framing scalar. The retained peripheral framing factor is preserved.
* Each new edge follows an edge-disjoint path in the source graph, with its winding equal to the sum along that path. Filter the source crossing order to the retained vertices. Every new cut edge requires a distinct old cut edge, so its width cannot exceed the source width.

The resulting [coherent family](coherent_family.json.gz) covers all 80 inputs with maxima U=34, V=34, left=18 and right=18. The [selected family](selected_family.json.gz) uses whichever saved plan has the smaller width, then cut area and crossing count. All 80 selected plans were independently checked as well. These are usable marked diagram specifications, including winding and framing factors; this work does not promote an evaluator or certify the original Lê construction anew.

For the exact closed-knot minimum, the standard eight-crossing PD admits order 7,6,5,4,3,2,1,0 with cut profile 4,4,4,4,4,4,4,0. Exhaustive subset dynamic programming checks every one of its 256 subsets and gives minimum width 4 for that graph. There is also a lower bound over all ordinary knot projections: every cut of a 4-regular graph is even. A one-component planar diagram of width at most 2 must start with a self-loop. Its two ports must be adjacent, otherwise it would be a separate component. The loop bounds an empty monogon on one side in S² and can be removed by Reidemeister I. Deletion and splicing preserve width at most 2 in the induced order. Induction gives the unknot. SnapPy verified hyperbolicity of this 8_11 exterior, excluding the unknot. Thus 4 is the global minimum for closed generic projections. Punctures can obstruct the monogon removal, so this argument does not prove a marked-family minimum. The [exact receipt](exact_knot_minimizer.json) contains the PD, all DP entries, optimal order and lattice walk.

The actual marked U vacuum graph, with 430 crossings and width 32, was also exported as an orthogonal [PLink diagram](8_11_marked_U_width32.lnk). Loading that file directly into SnapPy gives the same verified oriented link signature as the original knot. The [sidecar](marked_U_grid_sidecar.json.gz) retains its relative winding labels, framing factor, order, new group generators, relator and peripheral words. The width-4 closed-knot export independently passes the same round trip. SnapPy supplies the peripheral words of the reconstructed exterior; it does not recover the selected handlebody core or attaching-slide marking from a bare PLink file.

The additional attempts did not certify or improve the marked minimum. Sixteen seeded 500-step marked R1/R2/R3 searches kept U vacuum width 32. A wider beam of 1000 also kept 32; its first run took about 202 seconds and the remaining planned runs were stopped. Vertex-insertion order searches did not lower 32. A replayed relative PL triangle simplification reduced the U polygon from 207 to 149 vertices and its vacuum graph from 430 to 412 crossings, but kept widths 32/34 at powers 0/13. It was not pursued for other curves. Cardinality-cut MILPs timed out with numerical lower bounds only 3 or 4, far below the exhibited order; these provide no minimality certificate. Fewer vertices and crossings alone did not yield a narrower plan.

[verification.json](verification.json) records independent checks of all 80 coherent and 80 selected plans, all 80 deletion/winding/framing restrictions, the closed-knot DP and unit lattice walk, and the agreement of both PLink round-trip signatures. The verifier uses Python’s standard library and imports no skein evaluator. The geometry/search scripts additionally replace all applicable skein evaluation entry points with hard failures. No U/V coefficient, matrix, slide relation, annihilator or contraction runtime was computed. All work is isolated on branch `categorical`; production code and databases were not modified.

To replay the saved checks, run `python3 research/narrow_811_20261015/verify.py`. To regenerate geometry in a fresh output directory, the scripts use the existing `/usr/local/bin/sage -python` wrapper, which loads the installed SnapPy. Compile the optional order-search helper with `c++ -O3 -std=c++17 order_search.cpp -o /tmp/jonesrec-811-order-search`. The independent-scan checkpoints are intentionally partial for U/V: they were superseded by the complete component-restriction family. `MANIFEST.json` freezes the artifacts and source dependencies.
