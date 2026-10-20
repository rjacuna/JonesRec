# Compressed symbolic insertion action on 6_2

Local experiment only. No baseline evaluation or AWS operation was run.

## Method

The original rectangular contour gives a 24-strand cut. `thin_geometry.py`
contracts that rectangle at the same height, reducing the cut to 16 strands.
Exact rational checks preserve the membership of every peripheral intersection
with the height plane and both punctures in the nested contours. Thus the
core deformation crosses no peripheral strand or puncture. The collar also
contains no peripheral vertex or self crossing, has constant relative heights,
and uses zero radial winding. Per-side geometry certificates are in `thin/`.

The two fixed tangles are evaluated using the existing packed evaluator.
The exterior covector is propagated through one common annular circuit,
shared by U and V. `vector_action.py` applies the entire circuit to the packed
frontier. It avoids expanding the full annular tensor or compiling an image
for each individual matching. Both of those alternatives proved costly in
this experiment; their unfinished runs are retained separately.

Compression tests the exact channel polynomials against complete open
boundary vectors. A vanishing polynomial-vector residual certifies an invariant
finite-dimensional observable space; a nonzero rational minor certifies its
independence. The resulting companion action generates the U/V column
polynomials, after which the saved handle-slide relations reduce them into
matrix entries. No boundary-color interpolation or coefficient matching is
used. Insertion invariance of the slide quotient is not assumed.

## Measurement and recovery

`reverse_run.py` is the final candidate. It loads the newly computed fixed
tangles from `thin/` rather than repeating their computation. Its reported
total explicitly adds the original measured geometry and tangle preparation
cost (17.816769459 seconds) to its own work, loading, serialization and exact
verification. This is a staged measurement, not a single fresh-process timing.
The preparation process peak RSS must also be included when comparing memory.
The auxiliary small 5_2 action and streamed-Gram checks are outside that timer.

The complete generic target polynomials are opened only after generating the
new columns. Both reference matrices are checked entrywise over the exact
coefficient field. Saved slides are reused. No annihilation or independent
replay computation is included in this benchmark.

`saved_baselines.json` records the scopes of the existing measurements:
125.310570500 seconds for four-worker U/V construction after subtracting slide
evaluation, and 280.778739750 seconds for the serial raw-column evaluator with
its polynomial equality checks. The latter omits matrix reduction. Only the
serial receipt records peak process RSS, 525680640 bytes. No corresponding
aggregate peak RAM measurement exists in the saved four-worker receipt, so
one cannot claim a matched parallel-memory comparison.

Outputs are created exclusively rather than overwritten. Per-power covectors,
fixed tangles, logs and time receipts allow reuse of completed work. Failed or
stopped exploratory attempts are not included in the final candidate's timing;
`superseded_attempts.json` records them separately.

## Certified action

The 16-strand cut gives 12870 supported outside matchings, compressed to
observable rank nine. Degrees one, three, five and seven give nonzero open
vector residuals. Degree nine has exactly zero residual. An exact nonzero
specialized rational minor proves all nine covectors independent. This is a
minimal observable representation for this cut and outside tangle; it is not
a lower bound for every projection or a claim of global computational optimality.

With z denoting the insertion-action indeterminate, the relation is

    chi(z)=(z-y) product_(r=1..4)
      [z^2-(A^(4r)+A^(-4r))*y*z+y^2+(A^(4r)-A^(-4r))^2].

Here z is not the sequence shift notation: E remains the forward shift and Q
multiplication by the corresponding q-power, with E Q = q Q E.

## Final result and convention correction

**Exact equality passes:** all twelve generic polynomials and all 72 matrix
entries. The saved 6_2 inputs are mirror-corrected (see the original
`certification_62_20261015/run.py`). The first comparison failed
because the experimental geometry used the unreflected presentation. Reflection
inverts A and reverses the meridian slope. Before reflection, the required
negative-slope inner tangle satisfies the exact open-vector identity

    Vminus = A*x*U - A^2*Vplus.

`check_mirror_slope.py` independently constructs that inner tangle and checks
the identity, as well as equality of the outside tangles. `verify_corrected.py`
uses this identity, reflects A, and verifies the generic targets and both full
matrices with their saved framing convention. It does not assume a relation
between the reduced matrices. `verified/` contains the corrected outputs;
`reverse/columns.json` is deliberately retained as the original unreflected
output. The original failed comparison has not been overwritten.

| Measured stage | Seconds |
| --- | ---: |
| Fresh geometry and fixed tangles | 17.817 |
| Compile, compress and certify action | 634.978 |
| Shared inner projection | 217.471 |
| Generate columns | 5.767 |
| Slope-conversion identity and outer check | 8.273 |
| Corrected polynomial verification | 0.077 |
| Matrix reduction and equality verification | 0.781 |
| Staged total including original process overhead | 887.741 |

Peak process RSS: **4,735,844,352 bytes = 4.411 GiB**. This is about **7.08x
slower** than the saved four-worker adjusted U/V interval (125.311 s), or
**3.16x slower** than the serial raw-column benchmark (280.779 s). It uses
**9.01x** the saved serial process peak (501.328 MiB). Parallel aggregate peak
RAM was not recorded, so no equivalent parallel memory ratio is claimed.

The staged total includes the complete original process, including the failed
convention comparison, and the successful correction/verification work. It
excludes development time and the aborted exploratory alternatives, which are
recorded separately. Subsequent short-process startup overheads are not all
included; this cannot change the negative performance result. A one-second
macOS sampling diagnostic was taken during the action certificate phase.

The nine-dimensional action is mathematically valid, but its certification and
initial projection cost overwhelm the cheap recurrence steps. This remains
experimental and does not change the production evaluator. The conclusion
concerns this implementation and cut, not every possible insertion method.

`evidence.zip` preserves the successful action, fixed tangles, intermediate
powers, code dependencies, references and comparison receipts. Unpacked large
JSON files are ignored by Git to avoid committing duplicate representations.

The 192 MiB full tensor archive is retained locally, excluded from Git, and
identified by SHA256 in `archive_receipt.json`. The smaller tracked
`sources_inputs_receipts.zip` freezes sources, inputs and final receipts.
