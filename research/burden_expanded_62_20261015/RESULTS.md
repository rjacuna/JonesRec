# Expanded 6_2 burden experiment

This applies the broader 5_2 ordering search and the two experimental evaluators to the saved narrowed 6_2 marked presentations. **Only the slide family has completed arithmetic counts; U/V remain unresolved.** No matrix construction, annihilation computation, production-store modification, or change to the production evaluator was started.

The complete 20-slide family now costs **8,140,061 production-kernel updates**, versus 31,529,635 for the previous plans (**74.18% less**). Coalescing costs **6,342,171**, and sharing **6,262,435**, including template-building coefficient additions.

| Comparable scope | Previous plans | Expanded production plans | Shared-polynomial prototype |
|---|---:|---:|---:|
| Previously certified 18 slides | 20,228,632 | **5,440,973** | **4,219,935** |
| All 20 required slides | 31,529,635 | **8,140,061** | **6,262,435** |

The native work reduction on the directly comparable 18-input subset is **73.10%**. The two previously unresolved power-9 slides now complete within the 200,000-slot search budget. Across all 20 inputs, the previous peak live frontier slots were 238,813; the new peak is **52,799**.

The selected maximum **evaluation-order width increases from 10 to 14**. For the right slide with one core, both graphs have 32 crossings, but width 10 → 14 accompanies updates **84,647 → 18,792** and slots **9,461 → 1,202**. This demonstrates that a wider contraction order can be cheaper. It is not a statement about the geometric height width of a new closed-knot projection.

Five-trial warm median evaluation times for the 20 slides were **8.415 s** for the old production plans, **2.060 s** for the new production plans, **1.743 s** for coalescing, and **2.404 s** for sharing. As on 5_2, the lowest arithmetic count did not give the lowest elapsed time. Treat these as local host measurements, not universal timing guarantees.

Final numerical results are in `summary.json`. The comparison includes both the previously certified 18-slide subset (powers 0–8 on each side) and all 20 required slides (powers 0–9). For the two power-9 inputs, the old incomplete prefix plans were first evaluated under a larger bounded audit to establish a reference count. Thus their reference costs are newly measured costs of those saved plans, not previous minimum certificates.

## Search scope

The source is the earlier mirror-corrected b(11,7) presentation, with its winding labels, explicit parallel cores, framing scalars, and left/right attaching data. The new search preserves these marked inputs. It considers the previous exact/prefix plans and the original narrowed graphs, retaining the admissible marked move paths from each original graph.

For low-cost slides, every cyclic start and both directions of each saved crossing order are audited. For more expensive slides, the candidate set combines the eight best static cut profiles with eight evenly spaced starts in each direction, per seed. Every selected candidate must pass complete integer Laurent evaluation in the merged production domain ZZ[A^±1,x,y]. Acceptance uses measured updates, never the static ranking.

The exact candidate cap is 200,000 live frontier monomial slots and, before an incumbent is available, 20,000,000 updates. Once a feasible incumbent exists, its work count supplies the early stopping limit. Both raw slot count and cumulative work are monotone during the unnormalized transition, so these budget rejections cannot discard a candidate that would improve under the stated constraints.

The smaller winners receive exact overlapping five-crossing-window DP descent, with up to 16 passes. Larger winners receive a bounded four-crossing-window pass at every fourth starting position. The receipts say which five-window searches actually reached a complete stopping pass. The larger plans are **best-found improvements**, not newly certified local minima over all windows or R3 moves. There was no new exhaustive R3 search in this experiment.

The original source family already contains marked R3 reductions, and choosing between the source and previous graphs expands beyond reordering a single graph. New arbitrary core homotopies, R2 births, alternative two-bridge fractions, and triangulation changes were not attempted.

## U/V pilots and fail-fast limit

The zero-core U graph has 87 crossings. All **174** cyclic starts/directions of its saved order were tested, with no completed plan inside the audit budget. V received **69** recorded candidate orders across the previous-prefix and original seeds, including targeted cut profiles and spaced reversed starts; none completed. Its run was checkpointed and resumed with a bounded targeted selection rather than exhausting every cyclic order.

These are failures of particular recorded orders within the budgets. They do not prove U or V intrinsically expensive, nor say anything conclusive about their global minima. Higher U/V core powers were not expanded after these pilots failed. The saved trials retain exact budget messages; the verifier checks that every exclusion exceeded a stated slot or work limit. No uncapped U/V contraction was launched.

A further binary-tree pilot tested the existing `greedy`, `window`, and `window12` planners on zero-core U and V. All six exceeded the 200,000-slot cap. `fast_tree_audit.py` caches retained-table slot totals to avoid rescanning every table at every pair product; this changes audit overhead, not the evaluated contraction or operation model. Its exact outputs and all counters match nine completed 5_2 tree fixtures. The pilot is in `tree_pilot.json`; these failures do not rule out other contraction trees or fused arithmetic.

## Alternative evaluator arithmetic

`coalesced_burden.py` combines smoothing contributions to the same target and monomial shift before applying them to a state's polynomial. `shared_polynomial_burden.py` additionally combines contributions from different connectivity states when their coefficient polynomials are exactly equal. Both prototypes count their template-building coefficient additions as well as application updates and final factor products.

These are the same prototypes tested on 5_2. They have not replaced the production default. Their operation counts exclude hashing/sorting, connectivity, integer bit complexity, loop-factor construction common to the comparison, and additional template/interning memory. Fewer counted updates do not by themselves establish less elapsed time or RSS. The timing experiment records those separately.

`benchmark.py` uses five warm serial trials in rotated mode order, with no stores. Production timings use the ordinary uninstrumented evaluator; prototype timings retain their counters. Search/preparation time is additional and is not included in evaluation timings. These small-knot measurements do not by themselves predict performance on a larger knot.

## Verification

`verify.py` independently instruments the actual production evaluator on every successful slide plan and reproduces its integer coefficient polynomial and update/slot counts. Nine smaller selected slide plans also passed complete five-window local stopping verification; the other eleven received only bounded window searches.

It checks equality with the previously verified polynomial for powers 0–8, and re-audits the saved old prefix plans for the two power-9 comparisons. `verify_new_baselines.py` additionally instruments the production evaluator on those two reference plans to independently reproduce their newly measured counts. Every selected graph is connected to its original narrowed marked graph by replayed admissible moves retaining winding and framing.

For both new evaluators it independently derives each layer's template and application counts with Counters keyed by the actual polynomial tuples and an ordinary exact frontier reference. It confirms that both new outputs equal the production output. Five-window stopping certificates are independently repeated only where the producer reports them complete; partial high-cost searches are not promoted to minimum certificates.

This proves the counted savings and input-polynomial equality for the completed slide family. It does not prove a global minimum, a complete 6_2 U/V-family cost, or a fresh annihilation certificate.

To replay from the repository root:

```sh
/usr/local/bin/sage -python research/burden_expanded_62_20261015/verify.py
/usr/local/bin/sage -python research/burden_expanded_62_20261015/verify_new_baselines.py
/usr/local/bin/sage -python research/burden_expanded_62_20261015/benchmark.py
/usr/local/bin/sage -python research/burden_expanded_62_20261015/summarize.py
```

`slides.py` and `pilot.py` preserve/resume their sibling result files; move those receipts aside for a fresh search. `slides.json.gz` contains the selected marked graphs, orders, source move paths, arithmetic traces and search trials. The pilot receipts preserve the unsuccessful U/V trials. `verification.json`, `benchmark.json`, and `summary.json` contain the final checks, timings, and numerical comparison. `MANIFEST.json` binds the sources and evidence.
