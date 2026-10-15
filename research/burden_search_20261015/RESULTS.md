The new tool [structural_burden.py](../../twobridge/structural_burden.py) finds strictly cheaper families of assembled peripheral/core/slide diagrams for **5_2 and 6_1**. The complete 5_2 search ran first; only after its completed receipt existed did the 6_1 search run. The 6_1 receipt pins that predecessor’s digest.

The reduction is established by exact counts in the actual serial, in-memory, meridian-merged Laurent engine. Every selected input is no worse on either measure, and an input is changed only if at least one measure strictly decreases:

* **Storage:** the maximum number of polynomial monomial dictionary entries simultaneously held in the old and raw new frontiers, including entries awaiting zero cancellation. This counts slots, not bytes or process RSS.
* **Work:** coefficient multiply-adds in the sparse Laurent transition kernel, including the two final factor multiplications. It excludes connectivity processing, hashing, allocation, checkpointing and parallel scheduling; it is not a bit-complexity model for integer arithmetic.

The family storage measure is the maximum over inputs; family work is the sum. The baseline is the existing compiler with R3 iterations 200 and beam width 50. Both families use exactly the same initial Lê geometry, markings, core basis and framing conventions as their baselines.

| Knot | Complete inputs | Improved inputs | Coefficient multiply-adds before → after | Work reduction | Peak live polynomial slots before → after |
| --- | ---: | ---: | ---: | ---: | ---: |
| 5_2 | 20 | 18 | 2,447,108 → 1,888,101 | 22.84% | 60,692 → 47,686 (21.43% lower) |
| 6_1 | 26 | 23 | 5,218,923 → 4,682,366 | 10.28% | 86,422 → 86,422 |

**All crossing counts and peak edge-cut widths stayed unchanged.** Thus these savings would be missed by an objective using only those two statistics. Sixteen of the selected 5_2 inputs and seventeen of the selected 6_1 inputs have rewired marked crossing graphs; the other improvements change only the processing order. The outputs are a family of independently valid presentations for the assembled inputs, rather than one common planar drawing used for every core power.

The complete family is determined geometrically before the search. For 5_2, b(7,5) has rank 4: U/V powers 0..3 and left/right slide powers 0..5 give 20 inputs. The peripheral degree bound is 9. For 6_1, b(9,7) has rank 5: U/V powers 0..4 and slide powers 0..7 give 26 inputs, with degree bound 12. Exact evaluation attains these bounds, so the counted slide families are the ones needed by the actual matrix builder. Every slide is an independent assembled closure; no slide was manufactured by multiplying an evaluated relation by y.

The heuristic uses a capped coefficient-free census of reachable connectivity-and-winding states. It assigns a simple linear-in-depth estimate to polynomial support growth, and extrapolates a censored census using the remaining cut profile. This score is a guess, not a certificate. The search considers local marked R3 moves followed by available R1/R2 reductions, plus alternate crossing orders. It scores the assembled graph, including all cores. Every fourth walk step may select a worse guessed child to leave a local basin. With the tested settings, each input uses six walk steps, at most three sampled R3 neighbors per step, four alternate original-graph orders, a 3,000-state-visit prediction budget and at most four exact candidate audits.

An exact audit accepts a candidate only after evaluating it completely and checking the original polynomial. It retains the old plan if the candidate fails to dominate the incumbent. Every accepted change is additionally checked over ZZ[A^±1,x,xprime,y], before identifying the two meridians. The measured engine domain is ZZ[A^±1,x,y] with xprime=x, matching the default production longitude backend.

The saved move sequence is replayed from the baseline graph. Each R3 must be an admissible face in `graph_bracket.r3_faces`; deterministic R1/R2 reductions, winding labels and their scalar framing factors are checked at each step. No arbitrary homotopy or crossing change is admitted. This first version does not introduce R2 pairs or independently reroute core polygons. It finds better plans in this search class and makes no global minimum claim.

The cheaper-family claims were independently checked against the production engine, rather than trusting the search auditor. `production_audit` executes `longitude_laurent_engine.evaluate` with two anchored counter insertions in an in-memory copy of its source, and wraps its existing final multiply function. The source file is not modified. Its coefficient outputs and both burden counts agree with the separate auditor for every baseline and selected diagram: 40 engine evaluations for 5_2 and 52 for 6_1. The verifier also replays the marked moves and recomputes the unmerged polynomial equality for every improvement. See [5_2 verification](5_2/verification.json) and [6_1 verification](6_1/verification.json).

Both selected families were then passed through the existing matrix builder, using new empty private stores and the unmodified evaluation engine. The resulting full U and V matrices equal the matrices in the pinned, previously certified archives exactly. Their calibrated forward actions also agree. The existing checker freshly verifies the pinned operators against the rebuilt actions, including its regularity checks: the annihilation residual is (0,0,0,0) for 5_2 and (0,0,0,0,0) for 6_1. This is the same exact computational proof and trusted geometric premise as the existing certificates; it is not a new Lean proof. See [5_2 annihilation replay](5_2/annihilation.json) and [6_1 annihilation replay](6_1/annihilation.json).

Uninstrumented production-engine timings support the operation-count result. Three fresh processes per plan were run serially in baseline/selected/selected/baseline/baseline/selected order, with imports and receipt loading outside the timer. Every benchmark checks all exact outputs. Median complete-family evaluation times were:

| Knot | Baseline seconds | Selected seconds | Observed median reduction |
| --- | ---: | ---: | ---: |
| 5_2 | 0.7482 | 0.6012 | 19.65% |
| 6_1 | 1.4643 | 1.2844 | 12.28% |

These timings are measurements on this machine, not universal bounds. The search and audit itself took approximately 18.1 seconds for 5_2 and 36.5 seconds for 6_1, excluding independent verification. Consequently the first search plus one evaluation is more expensive than one baseline evaluation on these examples. The demonstrated gain is in evaluating the saved plans; reuse or a more expensive target is needed to amortize the search.

The [summary](summary.json) contains the counts, all timing samples and residuals. The compressed [5_2 receipt](5_2/receipt.json.gz) and [6_1 receipt](6_1/receipt.json.gz) retain baseline/selected diagrams, full orders, winding and framing data, predicted scores, exact layer traces, tested-candidate statistics, selected move sequences and polynomial equality witnesses. `MANIFEST.json` freezes source dependencies and artifacts. No production database, existing evaluator or background computation was changed; the only added production-directory file is the new tool.

Run a search in a fresh output directory:

```sh
/usr/local/bin/sage -python twobridge/structural_burden.py --knot 5_2 --output /tmp/burden-52
/usr/local/bin/sage -python twobridge/structural_burden.py --knot 6_1 --output /tmp/burden-61 --after /tmp/burden-52/receipt.json.gz
```

Replay the saved proof checks, including actual-engine burden counters:

```sh
/usr/local/bin/sage -python twobridge/structural_burden.py --verify research/burden_search_20261015/5_2/receipt.json.gz
/usr/local/bin/sage -python twobridge/structural_burden.py --verify research/burden_search_20261015/6_1/receipt.json.gz --after research/burden_search_20261015/5_2/receipt.json.gz
```

`certify_results.py 5_2` and `certify_results.py 6_1`, run with the same Sage wrapper, rebuild the selected matrices and freshly recheck the pinned annihilation certificates. `benchmark.py` and the per-trial JSON files provide the uninstrumented measurements. The default exact-audit budget is two million live monomial slots and 200 million multiply-adds; an exceeded candidate budget is recorded as a rejection, not a successful improvement. An exceeded baseline budget aborts the search rather than issuing a false certificate.
