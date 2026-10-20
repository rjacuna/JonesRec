# Compressed symbolic insertion action on 6_1

Exact construction succeeds. All ten generic polynomials and all 50 entries of
the two rank-five matrices agree with the saved independently computed inputs.
The experiment ran locally only. No AWS API or baseline evaluation was run.

## Construction

The saved 6_1 presentation is (p,b)=(9,7). The cut has 16 boundary strands.
Geometry checks exclude peripheral vertices and self crossings in the annular
collar, verify constant relative height signs, and verify zero radial winding.
Both sides have identical annular graphs and identical outer tangle states.
The inside/outside contractions are computed freshly, once per side.

Unlike the previous prototype, `CappedAction` first glues each exterior basis
state onto the annulus, then simplifies and contracts. It avoids first expanding
the full 16-crossing annular kernel. Four saved 5_2 exterior states were separately
checked against the earlier expanded action, including their full polynomials.

The covectors L,L T,... close in dimension five. The polynomial identity

    L T^5 + sum_(k=0..4) chi_k L T^k = 0

is verified coefficientwise on open boundary diagrams. Here

    chi(z)=(z-y) product_(r=1,2)
      [z^2-(A^(4r)+A^(-4r))*y*z+y^2+(A^(4r)-A^(-4r))^2].

Degrees one and three fail before degree five succeeds. A nonzero exact
specialized minor proves independence. The state is the five coordinates
(L R, L T R, ..., L T^4 R), obtained by one shared Gram projection, not by
five separately evaluated closed diagrams. Repeated multiplication by the
five-dimensional companion matrix produces columns 0 through 4. The 70 by 323
Gram pairing is shared across U and V. No boundary colors are evaluated or
interpolated. A and x,y remain symbolic.

Supplementary exact nonzero Hankel determinants for U and V prove reachable/
observable rank five in this unreduced linear model. This is not a global lower
bound on computation or other diagrams. Handle-slide reduction is applied
only after column construction; insertion invariance of the slide quotient
is not assumed. Saved slide polynomials are reused, as in the 5_2 experiment.

## Time and memory

One new fresh-process trial:

| Stage | Seconds |
| --- | ---: |
| Geometry for both sides | 0.16956 |
| Fixed-tangle contractions | 0.25875 |
| Compile, compress, certify insertion action | 0.08671 |
| Project both initial states | 0.28476 |
| Generate U/V columns | 0.06030 |
| Verify ten generic polynomials | 0.00867 |
| Matrix reduction and verify 50 entries | 0.22008 |
| Total including preparation, serialization and verification | 1.08908 |
| External process time including startup | 3.14 |

Peak process RSS is 274,284,544 bytes (261.578 MiB). No previously computed
inner/outer tangles are substituted in this run. Algebra uses the same saved
slides and reference matrices, opened for checking only after new polynomials
have been generated. The standalone supplementary Hankel check and unit test
are separate validation steps outside the benchmark timer.

## Saved baseline comparison and scope

The local logistics benchmark has three native 6_1 `new` trials with full
certification timings. Its median full-run process time is 4.94836 s, but that
includes longitude identities and annihilation, which are not part of this
experiment and must not be counted as a speedup here.

Using the stored event timestamps, the median U/V prefix, through exact matrix
comparison, is 2.11397 s. It includes 0.69161 s of fresh slide evaluation; the new
method uses the saved slides. Subtracting each trial's own slide timing before
taking medians gives 1.42236 s for the adjusted U/V work interval. Removing the
post-U/V interval and slide evaluation from each original process duration gives
an estimated 3.04740 s process prefix, compared with this experiment's 3.14 s.
These adjustments are in `saved_baseline_comparison.json`; they are estimates
from complete runs, not new standalone U/V measurements.

Thus the new measured in-process interval is 23% shorter than that adjusted
baseline interval, but the total process time is about 3% longer. Baseline
workers and immutable Store costs also differ from this experimental runner,
so this is not a controlled kernel speedup claim. Retain the implementation as
experimental; no end-to-end speedup has been established.

The saved baseline's median peak parent RSS is 281.203 MiB, measured across the
whole certification. It is neither U/V-only nor total memory of parent plus
workers. Comparison with 261.578 MiB here does not establish an equivalent
memory saving. The other saved compact-kernel benchmark has 246.516 MiB RSS
and 0.37596 s cold time, but covers all 26 raw polynomials and omits matrix
construction/verification; that timing is not substituted for a full U/V run.

## Evidence

`result.json`, `process.time`, and `run.log` contain the original measured run.
`action_certificate.json`, `observable_basis.json`, `companion_coefficients.json`,
and `reachability_certificate.json` retain the exact compressed representation
and proof checks. `columns.json`, `U_matrix.json`, and `V_matrix.json` contain
the answers. `comparison.json` documents the comparison limitations.
`source_manifest.json` and `sources_inputs_and_baseline.zip` freeze code, inputs,
reference matrices and original baseline receipts. Artifact creation refuses
an existing path, preserving completed evidence instead of replacing it.
