# Algebraic meridian and gamma insertions

The current paper uses separate fusion trees. A local meridional turn acts
by recoupling to its pair channel, multiplying by the full-twist eigenvalue,
and recoupling back. Gamma insertions use the existing block-channel
characters. No tree is required to diagonalize both operators simultaneously.

For adjacent colors r,s and their fusion channel e, the full twist is
`t^(sign * (e*(e+2) - r*(r+2) - s*(s+2)))`. This winding produces the connected
slope lambda+mu; it is different from inserting a separate meridian circle,
which acts by multiplication by alpha.

## Current runtime behavior

The common-tree optimization is disabled by default. The ordinary production
path remains the default, preserving existing diagram and cut choices.
`run.execute(..., algebraic_insertions='separate')` selects the tested
recoupling insertion path when shared-word data are available. It evaluates
the common left word once, applies the full twist in its native fusion basis,
and converts the U and V frontiers separately to the gamma tree. It evaluates
the common right word once and uses its character for every gamma power.
Resident frontiers remain sharded and checkpointed. The central backend
supports the same method. Source hashes and the insertion method enter the
run identity; U is still published before V.

`algebraic_peripheral.reconstruct` is the direct serial reconstruction path.
It also applies `meridian.full_twist` with local recoupling and does not assume
a joint diagonal tree. Internal algebra identifiers x and y mean alpha and
gamma, respectively. Reference matrix entries are not construction inputs.

## The 5_2 test at the existing fast cut

```sh
sage -python twobridge/benchmark_separate_insertions.py \
  --trials 3 --out out/new-separate-52
sage -python twobridge/benchmark_separate_insertions.py \
  --ordinary --trials 3 --out out/new-ordinary-52
```

These use the archived whole-half diagram and its existing gamma cut. The U
word and cut are unchanged. Crossings of a pair inside the enclosing gamma
loop commute with that loop, so the driver factors the extra full twist from
V using a checked local word identity. There is no new geometric cut search
or enhancement search. The ordinary control uses the original archived U,V
words. Geometry and exact slide polynomials are cached, while contraction
checkpoints are fresh for every trial.

All 32 matrix entries match in every trial. Median resident times are 3.423 s
with algebraic recoupling and 3.596 s for the new ordinary control. Their ranges
overlap, so this is comparable performance rather than a demonstrated speedup.
The historical whole-half result was 3.450 s. The earlier 48.694 s joint-tree
run used a different, much more expensive isolated-meridian diagram; that is
not a controlled comparison of the insertion formulas alone.

Results, source-bound runtime receipts, and the exact local factorization are
in [`REPORT.md`](../out/separate_insertions_52_20261029/REPORT.md).
The prior common-tree experiment remains archived in
`out/single_tree_insertions_20261029/`; it is not the production default.

## Base slide closures

`run.compute_slide_families` uses the same algebraic insertion path for the
two slide closures, called `left` and `right` internally and
$\mathcal L_k,\mathcal R_k$ in the paper. Each closure's two Morse halves are evaluated once.
The retained channel weights supply every gamma power; the scalar value at
power zero alone would not contain enough information. The new
`gamma_insertions.moments` advances these weights by successive character
multiplication and skips moments already present in the verified result cache.
The framing correction, character descent, and slide normalization are unchanged.

The preceding symbolic runtime already reused the base weights. This revision
makes that path explicit and shares its incremental insertion implementation
between slides and peripheral inputs; it does not remove a previously repeated
Morse evaluation in that runtime. The optional packed diagram evaluator remains
an independent method.

The fresh 5_2 test reconstructs both slide families, checks all twelve slide
polynomials against the archived values, then checks all 32 U,V entries against
the independent saved matrices. No saved slides are supplied to the evaluator.
Three one-worker resident runs took 18.735, 19.032, and 18.779 seconds, compared
with 21.056, 19.516, and 18.794 seconds for the preceding code on identical
inputs. The medians are 18.779 and 19.516 seconds; the ranges overlap, so no
clear speedup is established. The older 3.423-second figure excluded slide
evaluation and cannot be compared directly with these totals.

```sh
sage -python twobridge/benchmark_slide_reuse.py --out out/fresh-slide-reuse-52
sage -python tests/geometry/test_slide_base_reuse.py
```

The benchmark uses fresh Sage processes and checkpoints for each trial,
excluding geometry preparation and Sage startup from the timed region.
Results and frozen source snapshots are in
[`out/slide_base_reuse_20261029/`](../out/slide_base_reuse_20261029/).
