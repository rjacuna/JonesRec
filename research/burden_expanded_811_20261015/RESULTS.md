# Expanded 8_11 burden experiment

The techniques produced affordable exact **zero-core left and right slide contractions**, but did **not** unlock the full 8_11 family. Only **2 of the 52 required slide inputs** are completed here. The **28 U/V inputs remain unresolved**. No matrix construction, annihilation computation, or production-store modification was started.

| Completed input | First feasible serial updates | Refined serial updates | Coalesced prototype | Shared-polynomial prototype |
|---|---:|---:|---:|---:|
| Left slide, no cores | 37,653,790 | **36,994,121** | **29,726,718** | **29,578,346** |
| Right slide, no cores | 50,187,575 | **50,144,602** | **39,881,652** | **39,691,270** |
| Completed subset total | 87,841,365 | **87,138,723** | **69,608,370** | **69,269,616** |

The first column is the first completed order found during this run, not an old minimum or a previously measured family total. Sparse order refinement saved 702,642 updates; sharing saves a further 17,869,107 relative to the refined serial plans, about **20.51%**. Prototype totals include their template-building coefficient additions and final products. They do not include hashing/sorting, connectivity, integer bit complexity, shared loop-factor construction, or extra template storage. No wall-clock speedup is claimed for these 8_11 prototypes.

The refined left graph has **831 final monomials**, peak **1,599,739 live frontier monomial slots**, and evaluation-order width **16**. The right has **1,053 final monomials**, peak **1,381,425 slots**, and width **16**. Slots count monomial dictionary entries, not RSS or all simultaneous planner allocations. The maximum saved width of the uncomputed marked family remains an upper bound; this run does not prove a width minimum.

## Capped order search

The starting points are the previously verified b(27,19) mirror-corrected marked diagrams, including relative winding labels, ordinary parallel cores, attaching-slide data, and framing scalars. Each pilot uses the previous prefix-refined plan and the original saved narrowed graph. Admissible marked R3/reduction paths connect those variants; this run does not introduce a new peripheral marking or alternate knot fraction.

For each seed the candidate pool combines the twelve best static cut profiles with eight evenly spaced cyclic starts in each direction, explicitly including forward and reverse starts. Identical complete candidates are deduplicated. Exact evaluation, rather than static score, decides acceptance.

The cheap pilots use **200,000 live slots** and **20,000,000 updates**. None of those tested orders completed. The recorded counts are 52 cheap orders for each zero-core family, followed by selective slide escalation:

- Left: 52 cheap trials and one larger trial; the reversed prefix order completes at a 2,000,000-slot / 50,000,000-update cap.
- Right: 52 cheap trials and four larger trials. Two of its larger trials reached layer 107 of 112 before exceeding the 50,000,000-update limit. Repeating the first of those with the same 2,000,000-slot limit and a 75,000,000-update limit completes at 50,187,575 updates.
- U: 52 cheap trials, no completed order.
- V: 52 cheap trials, no completed order.

The larger slide candidates are ranked by completed-prefix progress and work before the cheap failure. This is a search heuristic, not a lower bound on the remaining computation. Budgets are explicit in every trial. No uncapped U/V evaluation was launched. `baselines.py` separately tests the prior forward orders with the same larger slot/work limits to distinguish the effect of reordering from merely raising the budget. Those forward controls exceed 2,000,000 slots at layers **46/99** and **50/112**, with only 17,497,197 and 19,777,377 prefix updates respectively. The reversed/refined plans finish within the same slot cap. This establishes a storage improvement over the forward orders. Their full arithmetic costs remain unknown, so no total-work percentage against those old forward orders is claimed.

## Limited exact order refinement

The complete five-window descent used on small knots would itself be expensive at these frontier sizes. Instead, `refine_small.py` selects eight disjoint adjacent pairs with the largest measured transition work on each completed slide and evaluates both pair orders exactly. It accepts only lower work within the 2,000,000-slot cap. The exact frontier after the pair is checked equal, so suffix costs remain unchanged. The final total is reconstructed from the measured transition trace and unchanged final products.

Four pairs improve the left input and one improves the right. This is a bounded search: not every adjacent swap, five-window permutation, R3 move, or other core isotopy is exhausted. **Neither a local nor a global minimum is claimed.** Selected `seconds` metadata is unset because these totals are reconstructed from transitions rather than obtained from a fresh timed full audit; independent production evaluation confirms them below.

## Scaling check and stopping point

A single reversal of the saved plan was tested for core powers **1 and 25** on each side, with 2,000,000 slots and 75,000,000 updates:

| Input | Failure layer | Updates reached before slot failure |
|---|---:|---:|
| Left, one core | 86 | 26,961,384 |
| Left, 25 cores | 77 | 38,086,212 |
| Right, one core | 96 | 41,496,477 |
| Right, 25 cores | 77 | 40,759,854 |

All four exceed the slot budget. These are failed orders, not proofs of intrinsic difficulty. They do not imply monotone cost in the number of cores. Other core powers were not evaluated, and no relation was obtained by multiplying an already evaluated slide. The complete 80-input family was deliberately not launched after these scaling probes failed.

The useful next target is a representation that reuses small tangle operators or work across core powers, or a substantially different certified marked diagram. More cyclic starts alone have not solved the observed growth. That is a research direction, not a claimed optimization or a reason to replace framed isotopy with arbitrary homotopy.

## Tree alternatives and planning improvement

The existing `greedy`, `balanced`, and `product` binary contraction heuristics were piloted on all four zero-core inputs. All twelve failed the initial 200,000-slot / 20,000,000-update budget. U/V and product slide plans exceed slots; greedy/balanced slide plans initially exceed work.

Because 20 million updates is below the newly known serial slide costs, the greedy/balanced slide plans were tested again against those actual incumbent costs. The left plans exceed 36,994,121 updates before completion. The right plans exceed 200,000 slots before completing. None beats the selected serial plan under that comparison budget. These tests use naive sparse product and separate accumulation costs; they do not rule out different trees, fused arithmetic, native polynomial multiplication, or a larger memory budget.

`tree_planner.py` adds a fast heap implementation of those existing cut-based heuristics. It maintains adjacency multiplicities and uses

    cut(A ∪ B) = cut(A) + cut(B) − 2 · edges(A,B)

instead of repeatedly scanning all graph edges for every candidate pair. This changes planning overhead, not the evaluated tensor contraction. `verify_planners.py` independently rebuilds edge counts at every merge and checks the minimum-score choice for all twelve large plans. It also compares plans with the old planner and reproduces exact polynomials on nine small fixtures. The audit retains cached table-slot totals so guards do not repeatedly rescan all retained coefficient dictionaries.

## Verification and reproduction

`verify.py` independently instruments the actual serial production evaluator on both selected slides, reproducing exact outputs and update/slot counts in ZZ[A^±1,x,y] with the production meridian identification. It replays the marked move paths, checks the sparse trace-cost identity, and independently derives both prototype counters from ordinary exact frontiers using polynomial-tuple Counters. Fresh runs of both prototypes reproduce their saved statistics and the production polynomials. No unmerged full arithmetic or fresh annihilation certificate is claimed.

`verify_auxiliary.py` checks the four scaling inputs' marked move paths and budget failures, plus comparative tree plan hashes and their guards. `verification.json`, `planner_verification.json`, and `auxiliary_verification.json` record the completed checks. `small_results.json.gz` retains the two usable exact polynomials, marked graphs, orders, source move paths and arithmetic traces. Pilot and scaling receipts preserve the failed attempts; `summary.json` gives the numerical scope without implying an all-family total.

From the repository root:

```sh
/usr/local/bin/sage -python research/burden_expanded_811_20261015/verify.py
/usr/local/bin/sage -python research/burden_expanded_811_20261015/verify_planners.py
/usr/local/bin/sage -python research/burden_expanded_811_20261015/verify_auxiliary.py
/usr/local/bin/sage -python research/burden_expanded_811_20261015/summarize.py
```

The exploratory scripts use sibling output files. Move those receipts aside before a fresh pilot run. `MANIFEST.json` binds the final source files, inputs and evidence. Production evaluators and stores remain unchanged.
