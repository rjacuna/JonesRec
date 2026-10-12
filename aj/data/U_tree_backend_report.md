# Branching U backend: completed small-knot experiments (2026-10-12)

New experimental backend: `twobridge/u_tree_engine.py`, version u-tree-v0.4.0.
Standalone producer: `twobridge/run_u_tree.py`. Production v2 is unchanged.
All computations keep the skein parameter symbolic and retain both puncture
variables until the existing trace conversion. No stored H/A guides the evaluator.

## Exact construction

A leaf contains the two crossing smoothings with their A and A^-1 weights.
A region table maps boundary-port pairings with signed two-puncture winding
labels to integral Laurent coordinate polynomials. Joining disjoint regions
connects the original edges between them, adds winding along concatenated
paths, and evaluates only loops that have actually closed. For a connection
from port a to b of winding w, if the internal path a->b has winding v, the
closed loop has winding v-w. For distinct paths a->a' and b->b', the new path
a'->b' has winding -v_a+w+v_b. Signs and port identities are never discarded.

Induction over the binary tree identifies every table with the sum of all
smoothings in its region. Cartesian products enumerate disjoint assignments;
joining and merging keys just reassociate finite sums/products in the same
commutative Laurent coefficient ring as v2. At the root all ports close, then
the original compiler factor and initial closed loops are applied. This is
an algebraic equivalence argument relative to v2's framed diagram and loop
classification premises, not an independent proof of the input geometry.

## Iterations and negative evidence

Greedy interface-width and product-cost tree plans can decrease individual
table sizes, but can create very expensive joins. On 5_1 higher core powers,
early unrestricted plans hit pair-product/planning guards. State-aware trial
plans also hit their topology pair guard. These attempts are retained in
out/U_tree_first.log, U_tree_second.log, U_tree_state_first.log,
U_tree_state_second.log and U_tree_cost_second.log, and the append-only
out/u_tree_benchmark.sqlite. They are not full successful regressions.

Fixed four/eight-crossing block trees pass full regressions, but are slower;
eight-crossing blocks help 5_2 much more than 5_1. Large polynomial products
were moved to exact compiled QQ multivariate arithmetic when beneficial by
size, with integral outputs and negative A shifts restored exactly. This
arithmetic change does not itself reduce connectivity states.

The default `window` planner computes coefficient-free reachable sweep
states as upper bounds (cancellations can only reduce actual support), then
uses dynamic programming to partition into blocks of at most eight crossings.
Each block is contracted locally; block outputs are joined sequentially.
The objective first minimizes the largest predicted table, then estimates
join work. A twelve-crossing variant gave no further peak reduction and
increased time. This is restricted branching contraction, not a general
optimal separator decomposition. It preserves the original graph/order.

## Fresh exact results

All required U powers, all actually required independent left/right slide
powers, and the complete reduced matrices match v2 on 3_1,4_1,5_1,5_2.
A separate standalone-driver regression also checks handedness calibration
and matches the four existing reduced traces exactly.

| Knot | v2 peak U table states | window peak | v2 U contraction seconds | window seconds |
|---|---:|---:|---:|---:|
| 3_1 | 51 | 33 | 0.003 | 0.031 |
| 4_1 | 262 | 76 | 0.023 | 0.147 |
| 5_1 | 3058 | 2860 | 1.896 | 4.967 |
| 5_2 | 1351 | 342 | 0.518 | 4.433 |

Times sum fresh contractions of every required U core power, including new
planner time, excluding the shared compilation (recorded separately), slides,
and checkpoint I/O. Benchmark order runs v2 first; local rule caches may be
warm. These are measured workstation times, not universal speed bounds.
Peak U table counts are maxima across all required U powers, not cumulative
states or total live heap. The new backend additionally records retained live
states and coefficient terms, because several child tables can coexist.

Separate tracemalloc profiles replay the largest required U core power for
each knot. Traced Python peaks in MiB (v2 -> window):
- 3_1: 0.038 -> 0.037.
- 4_1: 0.519 -> 0.185.
- 5_1: 37.195 -> 32.900.
- 5_2: 12.462 -> 4.601.

These exclude native Sage/Singular allocations and are not total process RSS.
Profiled timings are not used as runtime benchmarks. Nevertheless the measured
Python-allocation decrease establishes more than a change in table-count reporting.

## Persistence, progress and verification

The standalone runner uses its own append-only out/u_tree.sqlite; benchmark
attempts use out/u_tree_benchmark.sqlite. Node tables use immutable chunks of
at most1000 state entries, followed by a completion manifest of chunk hashes.
Chunk count bounds entries, not bytes for an arbitrarily large polynomial.
Completed nodes resume; incomplete writes never publish a completed node.
Source bytes and the compiled graph/tree are bound to each task. Reusing a
task with different mathematical inputs is rejected. State and pair-product
guards retain completed nodes. Progress uses the durable verbose stage reporter.

`test_u_tree.py` passes all planners on a small exact diagram, signed winding
gluing including self-loops, exact fast polynomial multiplication, guarded
resumption, idempotent reruns and rejection of changed inputs. Full four-knot
regressions additionally exercise all required core/slide placements.
Logs: out/test_u_tree_final.log and out/U_tree_driver_regression.log.

Run an isolated full U calculation:

```sh
PYTHONPATH=twobridge sage -python twobridge/run_u_tree.py --knot 5_2 --verbose
```

The output is a calibrated geometric trace input, not an annihilation proof.
No 6_3/8_11 contraction was launched, and existing workers were untouched.

## Evidence and remaining limitations

- U_tree_benchmark_51cd852b164e6729.json: final full symbolic comparisons and timings.
- U_tree_python_memory_731580e54ba9834b.json: separate Python allocation profiles.
- U_tree_driver_regression_33bc1673255f8acb.json: standalone full trace comparisons.
- U_tree_backend_summary.json: concise measurements and evidence SHA-256 hashes.

Keep v2 as the production default: this backend trades runtime for reduced
intermediate state counts and measured Python memory. The current planner
itself enumerates sweep topology with a100000-state guard; it is not yet a
scalable solution for 8_11. Next work should avoid that global planning pass,
use local/separator bounds, and reduce join multiplication cost. A better
separator tree is still a research direction, not a completed optimization.
