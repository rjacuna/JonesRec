# Categorical branch experiment results

The tested grid compiler and canonical gluing-algebra implementation did not make the small-knot computation cheaper. The inexpensive lift of SkeinA's group longitude failed an exact trefoil correctness test. These candidates were stopped without running larger knots. The full Korinman–Murakami construction remains an unimplemented alternative, not a rejected theorem or a demonstrated optimization.

All changes are isolated research scripts and receipts on branch `categorical`. The production evaluator, mathematical conventions, databases and existing checkpoints are unchanged. Here E shifts the sequence index, Q multiplies by its q power, and EQ=qQE. The local Kauffman parameter is t, with repository q=t^-4.

## Integer grid projections

The requested grid means horizontal and vertical edges in Z squared meeting at right angles. It does not mean coordinate-axis viewing normals. The implementation uses Spherogram's orthogonal integer-grid embedding without opening a viewer.

The marked crossing graph retains ordered ribbon ports, both puncture winding labels, loop factors and framing corrections. Every source edge is replayed through the inserted degree-two bends. The graph is evaluated with the existing exact generic Laurent evaluator, preserving independent puncture variables for the single-column tests. A grid layout is not allowed to discard the relative peripheral data.

The initial trefoil U vacuum column had ten crossings. Of the four grid sweep directions, the best raised peak edge cut from 4 to 6 and peak states from 12 to 15. The full symbolic polynomial agreed exactly. An exhaustive dynamic program checked all 1024 vertex subsets and certified that the current ordering's peak edge cut 4 is optimal for this fixed marked graph. This statement does not cover projections with different crossing graphs.

To test actual changes of projection, four seeded searches applied the production contractible-face R1/R2/R3 rules before drawing their outputs on the integer grid. These produced four distinct graph encodings. The best grid sweep cuts were 6, 6, 4 and 4; none improved the original cut. All four full generic polynomials agreed with the geometric reference. Two searches nevertheless lowered peak states to 6, so width alone was insufficient to decide their performance.

A full trefoil test therefore selected seed 2 once, then used it unchanged for every U,V column and required independent slide closure. The compiler replaces the baseline R3 seed and crossing-order choice, without first paying for the original order. At each diagram it chooses the best of the four grid sweeps. The remaining compilation, source hashing, store publication, framing and reduction follow the production builder. Each run uses a fresh process and a private empty store. The full U,V matrices match the archived generic matrices, and the slide rows match between the compared builds.

| Complete trefoil construction | Three measured times in seconds | Median seconds |
|---|---|---|
| Production | 1.0800, 0.9543, 0.9548 | 0.9548 |
| Selected marked grid compiler | 1.0013, 0.9432, 0.9569 | 0.9569 |

The 0.2 percent median difference establishes no speed improvement. Peak RSS was approximately 362 MB for both. Per-column state counts explain why the promising first column did not justify promotion:

| Column | Production peak states | Grid peak states |
|---|---|---|
| U on 1 | 12 | 6 |
| U on y | 51 | 128 |
| V on 1 | 14 | 16 |
| V on y | 43 | 65 |

The candidate fails the requested cost gate at the trefoil. No figure-eight or larger full grid build was run. This was a bounded search of four marked Reidemeister outputs and their grid sweeps, not an exhaustive search of grid diagrams or their stabilizations.

Receipts: [initial grid](grid_receipt.json), [exact fixed-graph cutwidth](grid_exact_width.json), [changed projections](grid_projection_search.json), and `grid_full_trefoil_*.json`. Scripts: [grid_cost.py](grid_cost.py), [certify_grid_width.py](certify_grid_width.py), [grid_projection_search.py](grid_projection_search.py), [grid_full_trefoil.py](grid_full_trefoil.py).

## Canonical triangulation and actual quantum algebra cost

Word length and tetrahedron count were not used as rejection criteria. The benchmark executes the vendored `QuantumAPolynomial` construction and `compute_skein_module` on the supplied original or canonical triangulation. The isolated adapter changes only the constructor's triangulation input; it does not edit upstream mathematics or the vendor files.

For 4_1 the two supplied triangulations are identical, including their decorated signatures. Both complete the requested elimination and produce exactly the same bulk relations and final generators. The measured totals were 1.485 and 1.471 seconds. This is a control, not evidence of an improvement from canonicity.

The first nontrivial comparison is 5_2. Its canonical triangulation differs from the original. Completed quantum-algebra preparation, including construction of the g-algebra and bulk relations, gives:

| 5_2 preparation | Original | Canonical |
|---|---|---|
| Total seconds | 2.587 | 6.576 |
| g-algebra generators | 12 | 16 |
| Bulk relations | 3 | 4 |
| Terms in bulk relations | 9 | 12 |
| Peak RSS bytes | 463405056 | 487047168 |

Thus the tested canonical input made this actual symbolic preparation about 2.54 times slower. This is stronger evidence than the peripheral word lengths, although it still does not predict every possible elimination algorithm.

Two earlier full-elimination attempts were stopped unfinished: original after 4 minutes 41 seconds and canonical after 3 minutes 17 seconds. They overlapped, so these are cost lower bounds and stop receipts, not isolated completed timing comparisons. Their relative final performance is inconclusive. A separate fresh production build computed both U,V matrices and every required slide for 5_2 in 4.685 seconds, matching the archived generic actions exactly. This failed the practical cost gate for pursuing the tested gluing-ideal implementation as a replacement. The gluing calculation also has not supplied the additional Jones identification needed to become the desired certificate.

No 6_1 or 8_11 quantum gluing computation was launched. The earlier read-only SnapPy size probe in the review is separate from these quantum tests. No conclusion about all uses of canonical geometry follows from this backend's rejection.

Receipts: [4_1 original](triangulation_original.json), [4_1 canonical](triangulation_canonical.json), [5_2 original preparation](triangulation_original_5_2.json), [5_2 canonical preparation](triangulation_canonical_5_2.json), [unfinished eliminations](triangulation_5_2_stopped.json), [fresh geometric reference](geometry_baseline_5_2.json). Scripts: [triangulation_cost.py](triangulation_cost.py), [geometry_baseline.py](geometry_baseline.py). Run with `/usr/local/bin/sage -python` so the existing SnapPy installation is loaded.

## Korinman and Murakami correctness gate

The paper's closure presentation uses a twisted multiplication. Its ordinary-product analogue is a different module; Section 8.2 explicitly distinguishes them. This prevents treating the existing classical SkeinA quotient as the required quantum skein quotient. [Korinman–Murakami, Section 8](https://arxiv.org/html/2211.04252v1#S8).

An exact local check makes the difference visible. In the fundamental coefficient block, the object decomposes into the channels V0 and V2. With the repository ribbon convention, balancing gives theta_B=P0+t^8 P2. The identity-braid closure relation with the second input equal to the unit restricts to theta_B-I. Its rank is 3 over the generic rational-function field; replacing twisted multiplication by ordinary multiplication gives rank 0 on that slice. The code checks these identities from the local Temperley–Lieb crossing and cup-cap matrices. This is a necessary closure check, not a construction of the entire quotient or a speed benchmark for U,V.

The cheap word-lift pilot evaluates SkeinA's corrected trefoil group longitude using the four-dimensional local right-action matrices from Murakami–van der Veen. It verifies the quadratic and inverse identities exactly. A separate Haskell run checks that the Python traversal returns the actual SkeinA word, after explicitly renaming SkeinA generators 1,3 to local ribbon generators 1,2. [Local word-action matrices](https://arxiv.org/html/2402.06891v2#S5.SS2).

The candidate was then compared with a freshly evaluated geometric trefoil U vacuum column. The geometric column's blackboard writhe is -2; its independently computed surface-framing factor t^6 is applied before comparison with the zero-framed group longitude. Filling both punctures gives a decisive exact mismatch:

* Cheap group-word trace: `-t^2-t^-2`.
* Surface-framed geometric U vacuum: `t^18-t^10-t^6-t^2`.

The residual is nonzero over Q(t), although it vanishes at t=-1. No scalar framing monomial can turn a two-term Laurent polynomial into this four-term polynomial. The failure is precisely why the longitude's ribbon crossing and closure data must survive the compiler: group-word equality alone forgets them.

The actual Korinman–Murakami construction has not failed this test, because the rejected candidate omits its twisted closure and full ribbon compilation. It has not passed the requested cheapness gate either: no complete U,V producer from that construction was built. Under the fail-fast instruction, the cheap direct lift was rejected at the trefoil rather than expanded into an untested large framework. Continuing the full route would be a new implementation effort carrying marked ribbons and the correct closure relations.

Receipts: [categorical checks and framed exact residual](categorical_gate_framed.json), [initial raw-bracket diagnostic](categorical_gate.json), [actual Haskell word check](skeina_word_check.json). Scripts: [categorical_gate.py](categorical_gate.py), [check_skeina_word.py](check_skeina_word.py).

## Stopping decision

Retain the production geometric evaluator. Do not promote the tested grid compiler, canonical gluing backend, or naive longitude word lift. These experiments supply no new annihilation certificate or minimality claim. All pilot processes have finished or were explicitly stopped; no large-knot computation was started or resumed.
