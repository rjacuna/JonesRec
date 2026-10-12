# Fusion-dimension ordering experiment

Recommendation: retain optimized v2's crossing order. Do not integrate either
candidate as the default U order. These experiments are exact but do not deliver
a reliable speed or memory improvement against v2, including after removing
avoidable ordering overhead. No 8_11 or 6_3 contraction was launched or resumed.

## Implementation and objective

`weighted_order_fast.py` supplies a real color-dependent fusion cost, not a
smaller beam. For a processed crossing subset, collect the colors on edges
crossing its boundary. Compute SU(2) multiplicities by the Clebsch–Gordan rule:
start m(0)=1; for each color c replace m with
m'(b)=sum_a m(a) for |a-c| <= b <= a+c, b=a+c mod 2.
The cost is m(0), with sum_b m(b) as a nonzero fallback for boundary sectors
having no total-zero channel. Beam states minimize (peak cost, cumulative cost,
current cost), at the SAME width 50 as promoted v2. The optional winding variant
multiplies this by 1+sum_e(|w_e.x|+|w_e.y|) over boundary edges.

The direct first implementation `weighted_order.py` scans the full edge set
for each candidate and was slow. The final incremental implementation toggles
at most four incident edge counts when adding a vertex and memoizes channel
multiplicities by the boundary color multiset. These are separate immutable
source versions and separate measurement receipts. The first version's losses
were not hidden by reporting only the faster implementation.

This is a heuristic for the existing punctured matching engine. It is not a
proved bound for frontier states: puncture winding sectors and sparse matching
support matter, and the frontier is not generally one disk Hom space. The
winding proxy depends on edge winding placement/gauge and is not an intrinsic
complexity invariant. In particular, it empirically worsens frontier growth.

On the promoted Laurent backend every actual strand has color one, including
each strand of a core cable. We do not falsely label an individual cable strand
by the core's aggregate color j. The monochrome cost then reduces to the
Catalan number of half the boundary size, a nonlinear cumulative objective
that can choose a different order while retaining the usual peak-cut target.
The supplied `edge_colors` interface supports genuine mixed colors in the
relative fusion evaluator; `check_colored.py` derives those colors from its
existing component metadata and verifies exact outputs.

## Why order changes preserve the framed output

Fix a compiled graph, including winding labels, original crossings, R1/R2/R3
simplification results and their scalar framing factors. The bracket is the
finite sum over the two local smoothing choices at each color-one crossing.
`step_match` composes the partial smoothing connectivity, adds the exact edge
windings and emits a loop factor exactly when a connected component closes.
Changing the order of elimination only reassociates this finite sum/product.
No crossing, crossing sign, winding, loop weight or scalar framing correction
is changed. Thus the final Laurent polynomial agrees. For actual colored
vertices the same argument uses each finite local crossing tensor from
`relative_fusion.crossing(a,b)` in place of the two smoothings. The beam only
chooses the sequence; it never prunes contraction states or polynomial terms.

This argument does NOT authorize arbitrary sorting of Morse instructions.
`compile_morse` creates a height-ordered cup/cap/crossing sequence whose live
strand positions and colors are inputs to each next instruction. Instructions
sharing a strand have dependencies; commuting disjoint events requires an
explicit port map. The current pivotal two-sided path already respects these
constraints: it contracts the prefix forward and suffix backward around the
fixed core insertion, reverses cups/caps via the pivotal adjoint, and pairs
with the existing fusion norms. We inspected this path but changed no Morse
instruction or pivotal normalization. A general tensor contraction order would
require retaining the complete tensor boundary instead of feeding an arbitrarily
reordered event stream to `act`, `cup` and `cap`.

## Exact regression and performance

Final complete receipt: `benchmark_8b313ebec7fe3cbe.json`.
First slower implementation receipt: `benchmark_f61319663c724bfc.json`.
The smaller prefix receipts are retained and are not substitutes for completion.
Both complete runs compare all colored U columns for 3_1, 4_1, 5_1, 5_2,
then run the unchanged full v2 core/slide reconstruction and reduction and
compare the entire resulting matrix exactly. This includes all slide columns
needed by the actual U degree. No selected-pairing proxy is substituted.
Output and order hashes, compile time, wall time and actual peak states are
in the receipts. All exact comparisons pass.

See `timings.md` for fresh same-scope totals and peaks. Final U totals, v2 to
plain fusion objective: 3_1 0.124→0.125 s; 4_1 0.259→0.286 s;
5_1 3.149→3.203 s; 5_2 1.167→1.200 s. Full core/slide totals are
0.302→0.282, 0.683→0.718, 4.025→4.015, 2.080→2.115 s.
The few small timing reductions do not establish a robust benefit. Plain
fusion worsens the 4_1 peak from 262 to 958, otherwise leaving these maxima
unchanged. Winding weighting raises the 5_1 peak from 3058 to 10229 and the
5_2 peak from 1351 to 3877. All runs finish below the 30,000-state guard.
No claim is made that either heuristic avoids the stopped 8_11 state guard.

`colored_4daf3c2facbbe919.json` separately verifies the multiplicity function
against enumeration of the existing fusion basis at every total for five
mixed-color lists. Genuine color-(1,2) trefoil and figure-eight diagrams agree
exactly with the unchanged colored evaluator using width 50. The plain
objective reduces the trefoil peak 388→176, taking 0.152→0.121 s, but raises
the figure-eight peak 1214→1355 (0.343→0.344 s). These are exploratory
mixed-color measurements, not a claimed improvement to the promoted Laurent
U pipeline, whose whole-column results above govern the recommendation.

Measurements use one process/CPU worker, fresh diagrams and contractions,
exact integer Laurent arithmetic, R3=200 and beam=50 for both alternatives
and v2. No timing reuses stored answers/frontiers. Local rule and module caches
are shared and warm within the process; ordering is v2 then candidates and
is not randomized. Recorded initial load averages in the final run were
5.63, 4.49, 3.83. Only single measurements per knot/variant/scope were made;
sub-0.02 s differences should not be interpreted as reliable speedups.

## Persistence and source binding

All code, SQLite bindings, receipts and logs are confined to this directory.
`research.sqlite` uses the existing append-only Store, including update/delete
and conflicting-insert protections. Candidate diagram identity includes the
complete spec/order, baseline implementation hash, experimental source SHA256,
objective and winding weight. Production compile is invoked with store=None,
so a candidate can never be stored under a production compilation identity.
Only explicitly candidate-bound evaluations persist checkpoints here.

Each completed benchmark saves its own source bytes and measurements. The full
upstream implementation manifest and bytes were additionally preserved into
this isolated database by `finalize.py`; manifest hash is
84bc0755de704e652b32656c819dced3d3b1975d0b2093a96ba94a9fddf1d0ea.
The frozen baseline is tag u-evaluator-v2.0.0, commit 3fff2f25, with its full
snapshot at out/skein_sources/u-evaluator-v2.0.0. No shared source, index,
branch/tag, production database, existing checkpoint or worker was modified.

Each complete benchmark deliberately trips a tiny frontier guard, resumes
that exact diagram/order namespace, compares its answer to a fresh exact
computation and repeats the completed evaluation idempotently. All pass.
Changing an order changes the diagram/task binding; no partial frontier is
migrated across orders. These tests establish software equivalence relative
to the same framed geometric input assumptions as v2, not an independent
geometric theorem or all-index Jones annihilation certificate.
