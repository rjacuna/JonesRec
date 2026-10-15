The deeper search found substantially lower burdens and certified local and restricted-class minima. **A global minimum over arbitrary marked projections remains unproved.** The search again completed 5_2 before proceeding to 6_1.

The objective is total coefficient multiply-adds in the existing serial merged Laurent engine, subject to the previous family’s peak live polynomial-slot budget: 47,686 slots for 5_2 and 86,422 for 6_1. This makes the optimization question precise; the earlier pair of storage/work measures alone defines a partial order rather than a unique minimum. Slots are dictionary monomial entries, not bytes or process RSS. The measured work excludes connectivity, allocation, scheduling and integer bit-complexity costs.

| Complete assembled family | Previous best work | New best work | Further work reduction | Previous → new peak slots |
| --- | ---: | ---: | ---: | ---: |
| 5_2, 20 inputs | 1,888,101 | **888,881** | **52.92%** | 47,686 → **23,444** |
| 6_1, 26 inputs | 4,682,366 | **1,061,296** | **77.33%** | 86,422 → **11,854** |

Relative to the original production-compiler plans, the cumulative work reductions are 63.68% and 79.66%. These are exact counts independently reproduced in the production evaluator, not predicted scores or timing estimates. No minimum-runtime claim is made. The [summary](summary.json) records the counts, proof scopes and fresh annihilation residuals.

The main new optimization is in [burden_minimize.py](../../twobridge/burden_minimize.py). After processing a subset of crossings, the exact connectivity/winding/polynomial frontier is independent of their processing order. Consequently, exchanging adjacent crossings changes only two transitions. The implementation computes both alternatives, checks that their resulting frontiers are exactly equal, and reuses the unchanged suffix cost. This makes exact local order descent much cheaper than reevaluating the entire diagram for every swap.

A raw new frontier’s monomial-slot count can only increase before normalization. A neighbor is therefore rejected as infeasible as soon as old plus raw-new slots exceed the cap. This early rejection substantially reduced search cost without discarding any feasible improvement. Candidate generation also uses longer marked R3 walks, available deterministic R1/R2 reductions, multiple seeds, and a mixture of best-guessed and diverse candidates. The heuristic search used eighteen walk steps, two seeds and eight exact-audit candidates per seed for each input. Every chosen move retains the winding labels and framing scalar.

After the exploratory search, [polish.py](polish.py) alternates exact order descent with a complete enumeration of all admissible single R3 moves from the incumbent. An R3 neighbor uses the inherited crossing order, filtered and renumbered if reductions remove vertices. It does not receive an arbitrary newly optimized order as part of that single move. Each accepted change is followed by renewed order descent. The final stopping certificates cover:

* Every adjacent crossing-order swap of the final plan.
* Every admissible single R3 move followed by the existing deterministic R1/R2 simplifier, with the inherited filtered order.

None lowers arithmetic work within the fixed family slot budget. All 20 plans for 5_2 and all 26 for 6_1 passed independent replay of this complete neighborhood check. These are local minima for that explicitly defined action set. A sequence that first increases cost, R2 births, other geometric core reroutings, or a different peripheral/handlebody presentation can still escape the local minimum.

For small graphs, the tool also computes an exact minimum over **all crossing orders**. It evaluates each subset frontier and verifies equality on every incoming transition. Exact transition work and live-slot counts then define a weighted Boolean-lattice DAG. Shortest-path dynamic programming, excluding transitions over the slot cap, gives the minimum. An independent verifier reruns the arithmetic and separately checks the recurrence from the saved edge-cost table.

| Input | Crossings | Subsets exhausted | Incoming transitions checked | Exact minimum work for this fixed marked graph |
| --- | ---: | ---: | ---: | ---: |
| 5_2 left slide, no cores | 5 | 32 | 80 | 56 |
| 5_2 left slide, one core | 9 | 512 | 2,304 | 199 |
| 5_2 right slide, no cores | 8 | 256 | 1,024 | 166 |
| 6_1 left slide, no cores | 7 | 128 | 448 | 114 |

There is a stronger finite-class result for the no-core left slide of each knot. [orbit.py](orbit.py) exhausts the entire reachable R3 orbit, with deterministic R1/R2 reductions and canonical vertex/gauge normalization after each step. It then exhausts every crossing order at every stored node:

* 5_2: **7 marked graph encodings**, closed under the stated moves; minimum **56 updates**.
* 6_1: **17 marked graph encodings**, closed under the stated moves; minimum **114 updates**.

These are encoding counts, not assertions that all nodes are geometrically nonisomorphic. The verifier checks every outgoing face and target, so this is an exhausted orbit rather than a sampled walk. It also checks the full unmerged polynomial at every node, production-engine costs for the winning plans, and root gauge-normalization invariance. The maximum transition storage in these two exhaustive orbit calculations is only 27 and 84 slots respectively, so the family storage caps do not bind. The exact certificates are [5_2 orbit](orbit_5_2_left_0.json.gz) and [6_1 orbit](orbit_6_1_left_0.json.gz). These classes exclude R2 births and other isotopies.

The large graphs have up to 52 and 66 crossings. The exact subset method would have 2^52 and 2^66 subsets on those fixed graphs, before considering alternative projections. It was not exhausted there. A basic output-support lower bound remains far below the exhibited costs: for the selected fixed graphs, family lower bounds are only 6,805 and 11,680 updates. These bounds do not apply unchanged to other presentations. There is therefore no matching global lower bound, and the family totals above must be called best-found upper bounds rather than global minima.

The [5_2 verification](5_2/verification.json) and [6_1 verification](6_1/verification.json) independently check the selected move sequences, actual production-engine counts, complete local neighborhoods, exact subset certificates and closed small orbits. Every selected diagram also agrees with its original input over ZZ[A^±1,x,xprime,y], before meridian identification. The cost measurements use the production domain xprime=x.

Both selected families were fed through the existing matrix builder in fresh private stores. The full U,V matrices and calibrated forward actions equal their pinned certified archives exactly. Fresh annihilation checks, including the checker’s regularity conditions, returned residuals (0,0,0,0) and (0,0,0,0,0). See [5_2 algebra replay](5_2/annihilation.json) and [6_1 algebra replay](6_1/annihilation.json). This preserves the existing exact computational proof and trusted geometric premises; it is not a new Lean proof. Production databases and existing evaluators were not modified.

The selected plans and certificates are in [5_2 polished receipt](5_2/polished.json.gz) and [6_1 polished receipt](6_1/polished.json.gz). Their parent `receipt.json.gz` files retain the deeper exploratory results; the polished files additionally contain complete R3-neighbor certificates. The 5_2 run was checkpointed and resumed; the resumed search uses the same objective and settings, with the sound early storage rejection. All final costs and certificates were recomputed independently.

To reproduce the search in fresh directories:

```sh
/usr/local/bin/sage -python twobridge/burden_minimize.py research/burden_search_20261015/5_2/receipt.json.gz /tmp/minimum-52
/usr/local/bin/sage -python twobridge/burden_minimize.py research/burden_search_20261015/6_1/receipt.json.gz /tmp/minimum-61 --after /tmp/minimum-52/receipt.json.gz
```

The research helpers use their sibling knot directories. To replay the committed proof checks:

```sh
/usr/local/bin/sage -python research/burden_minimum_20261015/verify.py 5_2
/usr/local/bin/sage -python research/burden_minimum_20261015/verify.py 6_1
/usr/local/bin/sage -python research/burden_minimum_20261015/certify_results.py 5_2
/usr/local/bin/sage -python research/burden_minimum_20261015/certify_results.py 6_1
```

`polish.py` regenerates the local stopping certificates from the deeper receipts; `orbit.py KNOT left 0` regenerates the small orbit certificate in a fresh artifact directory. `MANIFEST.json` binds the source files and data used here. Search/preparation cost is additional and is not counted as part of evaluating the saved plans.
