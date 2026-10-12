# Completed compact peripheral research

No certified four-plat replacement was obtained. Two useful safe operations were implemented: certified Morse projection selection and replayable relative PL triangle moves. The original Lê geometry and framing premises are retained. All source dependencies checked are identical to frozen optimized v2. All work is isolated here; no production changes or main-database writes.

## Full exact regressions

All 12 U/left/right diagrams passed both experiments on 3_1,4_1,5_1,5_2. Moment interpolation compares full coordinates on xp=x, including the required independent slide rows. Triangle moves compare full coordinates with x and xp independent, while preserving every explicit core copy used. The annular core colors are carried symbolically; A is never numerically specialized.

U comparison (seconds; candidate setup additionally charged):

|Knot|Optimized Laurent|Default moments|Selected moments|Setup|Events old/new|Width old/new|Peak states old/new|
|---|---:|---:|---:|---:|---|---|---|
|3_1|0.124|0.846|0.400|0.333|36/27|8/8|63/63|
|4_1|0.250|1.060|0.473|0.344|40/29|8/8|63/63|
|5_1|3.040|128.796|85.792|1.047|86/59|12/12|976/944|
|5_2|1.140|7.826|3.816|0.823|62/47|8/8|64/64|

The moment timing order runs baseline first with shared warm local-rule caches. These are fresh contractions, but the measured ratios are not isolated cold-process timings.

Triangle-move U comparison, with the same full core-color scope and framing transport:

|Knot|Vertices old/new|Fresh optimized v2|Triangle search + candidate evaluation|
|---|---|---:|---:|
|3_1|39/29|0.115|0.248|
|4_1|36/25|0.236|0.419|
|5_1|75/61|2.936|3.351|
|5_2|63/45|1.106|1.516|

The triangle search reduces polygon size but does not improve total time on these examples. The compile-only initial trial found no smaller Morse width. Core obstacles differ between the initial structural trial and full regression; use the full regression movie for every correctness claim.

## Bounded 8_11 geometry trial

No skein contraction was run. At most 25 triangle deletions were attempted against both punctures and one actual core circle. The 215-vertex polygon became 190 vertices. Results:

|Geometry|Horizontal shear|Events|Width|Crossings|
|---|---:|---:|---:|---:|
|original|10|486|24|463|
|original|-5|251|24|228|
|original|-1|rejected: core loop is not a certified contiguous block|||
|triangle25|10|629|24|606|
|triangle25|-5|269|24|246|
|triangle25|-1|rejected: core loop is not a certified contiguous block|||

The selected original shear -5 cuts events from486 to251 but leaves width24. After 25 triangle moves the same shear yields269 events and width24. Neither experiment resolves the v2 state guard, and higher core copies are not certified by the 8_11 movie.

## Recommendation and artifacts

Keep promoted Laurent r3=200/beam50 as default. Projection selection is a possible optional improvement for the moment backend, subject to setup costs. Triangle movies are useful correctness infrastructure, but their present greedy simplifier should not be promoted as a performance improvement. No restart of 8_11 or6_3 is justified by these results.

- `PROOF_AND_LIMITS.md`: relative isotopy/framing arguments and precise missing four-plat certificate obligations.
- `shear_search.py`, `regression.py`, `regression_receipt.json`: safe projection search and all-support generic regressions with peak state counts.
- `triangle_moves.py`, `triangle_regression.py`, `triangle_regression_receipt.json`: replayable elementary PL isotopies and full independent-puncture comparisons.
- `geometry_811.py`, `geometry_811_receipt.json`: bounded compile-only structural evidence.
- `source_binding.json`: frozen-v2 dependency hashes.
- `regression.sqlite`: isolated append-only final result bindings.

Exact rational segment/triangle tests also passed transverse, disjoint, coplanar-overlap and endpoint cases. All12 full-regression movies replayed successfully; a mutated removed vertex was rejected.
