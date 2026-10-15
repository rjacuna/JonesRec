# Local burden minima for 6_2 and 8_11

No annihilation computation or matrix construction was started. No production database, existing computation, or pinned certificate was changed.

The complete assembled families now have certified **local minima of a conservative structural workload envelope**. These are not certificates of minimum actual arithmetic cost. Separate exact-cost results are recorded for the inputs whose contractions fit the budget.

| Knot | Assembled inputs | Structural minima certified | Inputs with a strictly lower envelope | Sum of envelope bounds reduced | Maximum width |
|---|---:|---:|---:|---:|---:|
| 6_2 | 32 | 32 | 4 | 15.3744% | 18 → 18 |
| 8_11 | 80 | 80 | 19 | 2.5375% | 34 → 34 |

The reductions above concern an intentionally loose upper bound, not elapsed time or measured operations. This search does not establish that the full U/V families got cheaper in practice. Improvements with unchanged width illustrate why maximum width alone misses order and winding effects.

## Presentations and neighborhood

The starting points are the previously verified narrowed marked families: mirror-corrected b(11,7) for 6_2 and b(27,19) for 8_11, with the corrected V slope, peripheral framing factors, and explicit parallel cores retained. The source receipts and their hashes are included in the search receipts. This run does not reconstruct peripheral words or choose new core homotopies.

For 6_2 the inputs are U,V with core powers 0–5 and each slide with powers 0–9. For 8_11 they are U,V with powers 0–13 and each slide with powers 0–25. The earlier support witnesses determine those complete ranges.

A neighborhood consists of:

- Every adjacent swap of the crossing evaluation order.
- Every admissible marked R3 face, followed by the existing deterministic R1/R2 reductions. The surviving crossing order is inherited and renumbered.

An R3 move followed by an order reoptimization is a sequence of moves, not a single neighbor. R2 births, arbitrary core reroutings, larger order insertions, and walks through worse objective values are outside this certificate. Locality is relative to this explicit neighborhood and the stated storage constraints.

Each structural input keeps its own starting envelope slot cap. Thus the family statement uses a vector of per-input caps, rather than allowing one input to spend another input's unused budget. Exact-cost descent uses a common cap of 200,000 live monomial slots.

## Cheap objective and bound

At a processed prefix of i crossings let c_i be the number of boundary edges. For each winding coordinate let W_j be the sum of absolute winding labels over all undirected graph edges. Put D=(2W_1+1)(2W_2+1), and

    S_0 = 1
    S_i = (c_i−1)!! D^(c_i/2) (10i+1)(2i+1)^2.

Here (−1)!!=1. The graph is 4-valent, so every c_i is even.

A frontier connectivity is a matching of its c_i labeled endpoints. Each of its c_i/2 paths has two winding coordinates bounded by W_1,W_2: the path uses distinct source edges. There are at most (c_i−1)!! D^(c_i/2) such labeled states. This deliberately counts nonplanar matchings too.

In the merged engine domain ZZ[A^±1,x,y], at most 2i circles have closed. Hence |deg_A|≤5i and the nonnegative x and y degrees are each at most 2i before final framing factors. The polynomial support per state is bounded by (10i+1)(2i+1)^2. The same bound covers temporarily retained zero entries in the new frontier.

The live frontier slot bound is max_i(S_(i−1)+S_i). Each smoothing closes at most two circles; its loop factor has at most four terms. With two smoothings, the transition update count is at most

    H = 8 Σ_(i=0)^(n−1) S_i.

This bounds coefficient multiply-adds in transitions, excluding the two final scalar-factor multiplications, hash/connectivity work, integer bit complexity, and physical memory overhead. It is a very loose bound. Its magnitude must not be interpreted as a prediction of actual work.

The cheap search minimizes H subject to the input's fixed starting live-slot bound. It accepts strict decreases and stops only after a full pass over both neighborhoods finds none. Receipts contain the final neighbors, orders, marked move paths, and all objective values. Verification recomputes the objective using an independent interval-difference calculation of the cuts and explicitly tests every adjacent swap.

## Exact arithmetic follow-up

`probe.py` applies capped standalone skein contractions; it never calls a matrix builder or annihilation checker. Every saved U/V baseline exceeds 200,000 live slots. All 80 saved 8_11 inputs exceed that budget. All four larger zero-core U/V probes also exceed 2,000,000 slots. These are exceeded budgets for these particular orders, not lower bounds over all presentations.

`burden_prefix.py` attempts exact adjacent-order improvement before the cap is reached. A stopped prefix is explicitly marked incomplete and supplies no full arithmetic local-minimum claim. For 8_11 the zero-core slide pilots also fail; further nonzero-core slide prefix searches are skipped to fail fast. Their structural minima remain fully checked.

Where evaluation completes, `refine.py` descends on the actual scalar-update count, including final factor products, and exhausts the exact adjacent-swap/R3 neighborhood under the 200,000-slot cap. `verify.py` replays each marked move, checks polynomial equality with the starting graph, independently instruments the production serial evaluator, and repeats the local tests. A neighbor may be excluded only after exceeding the storage cap or already exceeding the incumbent's work count.

For 6_2, all 18 slides with core powers 0–8 reached independently verified exact arithmetic local minima. Seventeen strictly improved and one stayed unchanged:

| Exact 6_2 slide subset | Before | After |
|---|---:|---:|
| Scalar updates | 20,549,289 | 20,228,632 |
| Peak live monomial slots | 192,635 | 188,725 |

This is a 1.5604% work reduction for this subset. The two power-9 slides and all twelve U/V inputs remain incomplete under the exact budget. No 8_11 input received an exact arithmetic local-minimum certificate. All 112 structural-envelope certificates did pass independent verification.

Final counts and operation totals are in `summary.json` and the per-knot verification receipts. The unfinished U/V contractions are not included in any exact family-total claim. No global minimum over arbitrary marked diagrams is proved. No new matrix equality or annihilation certificate is claimed.

## Reproduction

Run from the repository root with the wrapper that includes the installed SnapPy package:

```sh
/usr/local/bin/sage -python research/burden_62_811_20261015/probe.py
/usr/local/bin/sage -python research/burden_62_811_20261015/search.py
/usr/local/bin/sage -python research/burden_62_811_20261015/refine.py 6_2
/usr/local/bin/sage -python research/burden_62_811_20261015/refine.py 8_11
/usr/local/bin/sage -python research/burden_62_811_20261015/verify.py 6_2
/usr/local/bin/sage -python research/burden_62_811_20261015/verify.py 8_11
/usr/local/bin/sage -python research/burden_62_811_20261015/summarize.py
```

Search/refinement checkpoints are resumable. Verification does the independent work again. Remove or move the output receipts to perform a fresh search rather than resume. The manifest binds the final source and evidence files.
