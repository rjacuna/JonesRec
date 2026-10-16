# Five exact 5_2 optimization experiments

All eight measured configurations reproduced all 20 saved reference polynomials. Each used three fresh Sage processes and five warm full-family evaluations per process. The experiments ran sequentially; the order was reversed in round two. Timings exclude Sage startup, loading the fixed reference dataset, and output comparisons.

| Method | First family, including setup | Warm full family | Peak Python-tracked allocation |
|---|---:|---:|---:|
| Current packed kernel | 0.1780 s | 0.1753 s | 1.213 MiB |
| Compact boundary states + polynomial IDs | 0.1714 s | 0.1661 s | 0.764 MiB |
| Monomial-normalized sharing | 0.1854 s | 0.1836 s | 1.327 MiB |
| Four destination batches | 0.4340 s | 0.4415 s | 1.049 MiB |
| One resolved crossing, both branches | 1.6011 s | 1.0441 s | 7.088 MiB |
| Cached one-crossing operators | 0.2623 s | 0.0699 s | 14.139 MiB |
| Cached two-crossing operators | 0.2907 s | 0.0644 s | 10.618 MiB |
| Cached three-crossing operators | 0.3556 s | 0.0640 s | 10.462 MiB |

## Findings

1. **Compact representation is a modest time improvement.** Evaluation is 5.25% faster and first-pass cost including layout preparation is 3.71% lower. All three independent process medians improve. Peak Python-tracked allocations fall by 37.00%. Whole-process peak RSS remains about 242 MiB, so no whole-process memory saving is established on this small case. The arithmetic count is unchanged: 66,851 packed applications plus 46,094 template additions.
2. **Monomial sharing did not improve time.** It cuts packed applications to 64,981 (2.80% fewer), or combined packed/template updates by 1.66%, but takes 4.78% longer. Normalization overhead dominates on these inputs.
3. **Destination batching did not improve time.** Four batches reduce Python-tracked peak allocations by 13.50%, but take 2.52 times as long. It remains a memory/time tradeoff, not a speedup.
4. **The tested slicing plan is worse.** Resolving one crossing near the maximum cut and independently replanning both branches takes 5.96 times as long after planning and about 9 times the first-pass cost. This rejects that specific selection/planning policy, not all possible slicing.
5. **Open-tangle memoization helps repeated kernels but not the first family.** Two-crossing operators yield a 63.26% reduction in warm evaluation time (2.72x), but first-family cost is 63.31% higher and peak Python-tracked allocation is 8.75x the baseline. One- and three-crossing blocks show the same qualitative tradeoff. The first-family timings include constructing and sharing operators across distinct columns; the warm timings then reuse all operators for the same inputs. The production Store already caches complete final polynomials, so these warm figures alone are not an improvement over the existing repeated-input workflow. More reuse between genuinely different inputs is needed.

## Validation and scope

`verification.json` records independent comparisons of 40,292 reachable compact transitions with the existing graph transition, every reference/monomial/batched intermediate frontier on all 20 inputs, and wider-than-64-bit signed coefficient checks. All final outputs are compared with the saved exact reference polynomials. The compact encoding also round-trips 300 boundary ports and winding labels of size 10^50.

No production defaults were changed. No 6_2, 6_3, or 8_11 performance inference is claimed. This measures diagram evaluation, not complete matrix construction or annihilation certification. Search and checkpoint serialization are outside these timings. Tangle construction operations are included in cold time but not the reported warm application counts.

Raw independent-process measurements: `trials_1792130946942281000/`. `MANIFEST.json` and `sources.json.gz` preserve hashes and exact Python sources. Earlier pilot logs and the interrupted preliminary trial directory are not part of the reported experiment.
