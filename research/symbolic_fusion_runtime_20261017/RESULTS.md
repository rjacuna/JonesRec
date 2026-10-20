# Local validation and optimization results

All times below include preparation/search, a fresh Sage process, and exact verification. Saved slide polynomials are shared inputs. No historical baseline was rerun. New computations generated every U/V entry; 6_2 also verified all 18 generic polynomials from the prior symbolic experiment. These runs do not include annihilation or independent replay.

| Knot / variant | Total seconds | Sampled sum of process RSS (GiB) | Exact U/V |
|---|---:|---:|---|
| 5_2 / optimized_default | 2.436 | 0.238 | yes |
| 6_1 / optimized_default | 2.781 | 0.240 | yes |
| 6_2 / planned_prefix_fuse8 | 23.701 | 2.306 | yes |
| 6_2 / planned_prefix_fuse4 | 23.950 | 1.311 | yes |
| 6_2 / planned_prefix_fuse2 | 26.059 | 0.817 | yes |
| 6_2 / fuse16 | 23.965 | 4.299 | yes |
| 6_2 / fuse8 | 23.454 | 2.305 | yes |

The current-runtime serial control for 6_2 took **44.834 s**. The two eight-worker runs took **23.701 s** and **23.454 s** (about 47% less total time). Four-worker runs took **24.041 s** and **23.950 s**; the small difference is not evidence of a decisive speed advantage for eight workers on every input. Sixteen workers took 23.965 s and used more memory. The preferred entry point uses up to eight recoupling workers for rank >= 6 and one for the tested smaller knots. A larger frontier can override that count and reserve.

The final small-knot default-path results were 2.436 s for 5_2 and 2.781 s for 6_1, compared with 3.094 s and 3.311 s for their current-runtime serial validation controls. These are short runs and are not presented as stable hardware speed ratios.

Parallelism is restricted to recoupling groups. Two simultaneous raw halves took 47.078 s on 6_2; denominator-cleared arithmetic took 52.760 s; all-event parallel variants exceeded their test budgets. These slower alternatives remain explicit experimental options, not defaults.

The Morse shear changed from +10 to -10 after a bounded support-only search. Expanded screening of 16 shears found no better candidate by peak support and arithmetic-transition count. Prefix reuse then eliminated repeated raw V contractions via exact identical-event witnesses. The search is not a proof of a global minimum.

Memory values are sampled sums of process RSS and can double-count shared pages; they are not physical/unique allocation measurements. On this Mac, unique memory is unavailable. Peak parent RSS for the final eight-worker run was about 318 MiB; using that alone would hide worker memory.

Nineteen runtime regression tests pass, including native recoupling headroom fallback, pressure while waiting for a worker, corruption, interrupted publication, safe stop/resume, and exact forward/reverse kernels. Five memory-policy tests pass. Source snapshots and immutable per-run receipts are retained.

Receipts:
- `final_tuning_1792212380619841000/summary.json`
- `upper_workers_1792212480953426000/summary.json`
- `prefix_1792212114145514000/summary.json`
- `tuning_1792211559996740000/6_2/serial_final/verified.json`
- `expanded_projection_1792212104974593000/selected.json`

The original 6_3 source/checkpoint is untouched. A separate migration converts its 214,416-state completed raw half to checked structural storage; migration is not a diagram evaluation. The user subsequently authorized resuming 6_3 locally after verification. Its launch and restoration evidence is recorded separately. No AWS operation was performed.
