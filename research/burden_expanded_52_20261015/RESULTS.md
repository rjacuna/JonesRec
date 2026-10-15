# Expanded 5_2 burden search

The old local minimum was not global: the complete 20-input 5_2 family now needs **384,552 counted coefficient updates** in the unchanged production serial evaluator, down from 888,881 (**56.74%**). Peak live frontier monomial slots fall from 23,444 to **7,217**. The maximum saved crossing-order width remains **10**.

Two new experimental evaluators lower the operation count further. Every number below covers all 20 assembled U/V/slide inputs, not just the vacuum diagram.

| Evaluator and saved plans | Counted coefficient updates | Median evaluation seconds |
|---|---:|---:|
| Production serial evaluator, previous best plans | 888,881 | 0.30405 |
| Same production evaluator, expanded plans | **384,552** | **0.14853** |
| Coalesced smoothing-stencil prototype, expanded plans | **330,643** | **0.13732** |
| Shared-polynomial prototype, expanded plans | **326,028** | **0.15993** |

Prototype totals include the extra coefficient additions used to construct their templates. They exclude hashing, sorting, connectivity, shared loop-factor construction, integer bit complexity, and temporary template memory. Consequently fewer counted updates do not automatically mean less runtime: sharing won the arithmetic comparison, while the simpler coalesced prototype won this timing comparison. Choosing the lowest-count kernel separately for each input yields 325,858 updates, but that is not a minimum-runtime selector.

Timings are seven warm same-process trials in rotated method order, serial and without stores. The production timings use its uninstrumented evaluator; prototypes retain their audit counters. They are small local measurements, not a universal speed guarantee. Search/preparation cost is additional and greatly exceeds the time saved on one 5_2 evaluation. The saved plans can be reused. No production default or database was changed, and **no annihilation computation or matrix construction was started**.

## Why unchanged width was not an obstruction

For 6_2 and 8_11 the previous runs only observed unchanged maximum widths of 18 and 34 while optimizing other objectives. They did not prove these widths minimal, even locally for a width-only objective. In particular, a minimum of the structural workload envelope is not a width-minimality certificate.

Adjacent swaps only change one intermediate cut. Single R3 tests used the inherited crossing order. A useful path may require coordinated reordering, changing the starting point, or intermediate worse orders, so those neighborhoods can miss much better plans. No matching lower bound for the complete marked diagrams was obtained.

Width counts exposed ports. Arithmetic depends on which winding-labelled connectivity states occur, their polynomial supports, loop factors, and cancellations at every layer. Maximum width discards most of that information. Even cut area can rank plans incorrectly:

| 5_2 input | Previous → new updates | Peak width | Cut area | Peak connectivity states |
|---|---:|---:|---:|---:|
| V with two cores | 218,386 → **43,257** | 10 → 10 | **292 → 294** | 648 → 241 |
| V with three cores | 428,037 → **113,486** | 10 → 10 | 392 → 390 | 1,066 → 250 |

The two-core V plan becomes much cheaper even though its cut area increases. Thus optimizing arithmetic directly matters; narrowing a projection is only one possible way to help.

## Expanded search

The objective and family storage constraint remain the previous ones: minimize the serial engine's coefficient multiply-add count under a fixed cap of **47,686 live frontier monomial slots**. Slots count dictionary entries, not RSS bytes or all temporary planner allocations.

`burden_block_search.py` performs exact shortest-path DP over subsets inside overlapping four- and five-crossing windows. Every ordering in a window is considered, including ones reachable from the incumbent only through worse adjacent-swap orders. For a fixed processed subset the exact frontier is independent of processing order. The DP checks equal resulting frontiers on incoming transitions and uses exact work/slot costs. Suffix work is unchanged when the same window subset is finished. Accepted windows update the saved transition trace; a complete audit independently checks the final cost and polynomial.

`rotations.py` tests every cyclic starting point and both directions of each old saved order, with sound monotone early budget rejection. This alone brought V2 to 46,234 and V3 to 115,636 updates before additional refinement. These are evaluation-order changes on the same marked graphs; they do not require a new knot projection.

The search also tests R3 moves followed by order descent, allowing an R3/order combination that the old single-move certificate did not cover. Compound-move budgets varied across the checkpointed run: the first three completed inputs used broader full-face trials; later inputs used up to six guessed faces per round for four rounds. Rotated orders seed later inputs where available. The receipts retain actual trials and marked move paths rather than implying a uniform exhaustive search over compound moves.

Final polishing and independent verification establish local minima for:

- All permutations of every contiguous crossing-order window of at most five crossings.
- Every admissible single marked R3 followed by deterministic R1/R2 reductions, using the inherited surviving order.

These hold under the stated cap for every final input. Sixteen inputs strictly improve. This is a larger local neighborhood, not a proof of a global minimum over all orders, projections, core isotopies, or algorithms. R2 births and arbitrary core reroutings remain unimplemented.

## Other evaluator experiments

`coalesced_burden.py` combines the two smoothing contributions for a fixed connectivity state when they feed the same target and monomial shift. Cancellation and combination happen before applying the stencil to every coefficient in that state's polynomial. This saves repeated polynomial work. Loop factors use the same per-layer cache pattern as the production evaluator.

`shared_polynomial_burden.py` additionally interns exactly equal frontier polynomials. Contributions from different connectivity states can be combined when their target, polynomial, and monomial shift agree. It uses exact coefficient equality, not a numerical hash assumption. Sorting/hashing and template storage create overhead, explaining why its lower arithmetic count did not win the timing pilot. Normalizing polynomials up to scalar or monomial factors was not tested.

On the old 888,881-update plans alone, the shared prototype already reduced work to 732,536 and coalescing to 736,525. These gains are separate from the search improvements.

`tree_pilot.py` audits the existing binary contraction planner's `greedy`, `window`, and `window12` plans on all 20 old selected diagrams. All **60** candidates exceeded their input's old sweep work count before finishing. The audit includes sparse product work and separate destination accumulation, uses the same meridian quotient, and fails fast. Nine completed small-slide audits with larger budgets also reproduce the expected exact polynomials (`tree_sanity.json`). This rejects these specific parenthesizations and arithmetic strategy; it does not rule out better tensor contractions or a fused implementation.

Further candidates suggested by these results are:

- Optimize the new stencil/shared evaluator's own count instead of selecting its input plans using the old kernel's objective.
- Compile reusable small tangle transfer operators; share geometry-only transitions and suitable prefixes across U/V/core-power/slide families. The current interning experiment shares only within one input and one layer.
- Move polynomial application, monomial shifts, and exact interning to native code. The current serial production hot loop is Python dictionary arithmetic; lowering its overhead can matter as much as reducing update counts.
- Try larger order insertions, order/diagram walks through worse states, and certified R2 births or framed core isotopies. These expand the presentation space but require additional move bookkeeping.

None of these untested candidates is claimed to save time. In particular, arbitrary homotopy through other components or punctures is not a permitted framed-link isotopy.

## Verification and artifacts

`verify.py` independently instruments the actual production evaluator on all 20 final plans and reproduces their operation counts and polynomials. It replays every admissible marked move, checks equality with the previous selected diagrams in the **unmerged** ring ZZ[A^±1,x,xprime,y], and repeats the complete five-window and single-R3 local checks. No meridian identification is needed for the generic equality check.

For both new evaluators it independently derives per-layer template and application counts using Counters keyed by the actual polynomial tuples, using the ordinary exact frontier as the reference. It confirms the new output equals the production polynomial. This counts all template-building additions, including those whose contributions cancel. The verification receipt is complete for all 20 inputs.

`final.json.gz` contains the selected graphs, winding/framing data, orders, move paths, per-layer costs, and local certificates. `receipt.json.gz` and `rotations.json.gz` retain exploratory results. `shared_pilot.json`, `tree_pilot.json`, `benchmark.json`, `verification.json`, and `summary.json` record the separate experiments. The manifest binds sources and evidence.

To replay the final checks from the repository root:

```sh
/usr/local/bin/sage -python research/burden_expanded_52_20261015/verify.py
/usr/local/bin/sage -python research/burden_expanded_52_20261015/benchmark.py
/usr/local/bin/sage -python research/burden_expanded_52_20261015/summarize.py
```

The search scripts use sibling output files and resume checkpoints. Move their output receipts aside for a fresh exploratory run; run `rotations.py`, `search.py`, then `finalize.py`. Fresh exploration may find different plans because the original run varied budgets while checkpointing, but the committed final plans and costs replay independently. No fresh annihilation certificate is claimed or required for this experiment.
