# Reachable/observable compression of the 5_2 insertion action

The symbolic action is now five dimensional, compared with 346 materialized
boundary-state images in the first annular experiment. Both U and V are exact:
all eight unreduced column polynomials and all 32 matrix entries match the saved
references. No AWS work and no direct-baseline or uncompressed-baseline rerun.

## Measurements

| Quantity | Saved direct baseline | Saved uncompressed insertion | Compressed insertion |
| --- | ---: | ---: | ---: |
| Work, including verification | 0.392 s | 6.053 s | 0.689 s measured; 0.995 s with prior preparation charged |
| Whole process | 1.988 s median | 6.510 s | 2.470 s measured; 2.776 s with prior preparation charged |
| Peak process RSS | 244.266 MiB | 256.203 MiB | 245.938 MiB |

The new process loads the previously saved open tangles and one annular kernel.
It does not read saved target columns until verification. Loading, compression,
projection, minimality certificates, generation and exact verification are timed.
To avoid hiding preparation costs, the prior measured 0.305871 s for geometry
and fixed-tangle contraction is added in the cost-accounted columns. These are
estimates for complete fresh preparation, not newly measured cold runs. Peak
RSS is for the new measured process; upstream preparation was not remeasured.
Baseline numbers are the saved three-run median and maximum RSS. Only one new
run was performed; runtime build and cache noise remain comparison limitations.
The previous run deferred expensive imports into verification, whereas this run
imports Sage before the internal work timer; whole-process times include both.

The cost-accounted process is about 57% shorter than the uncompressed insertion
implementation, but about 40% longer than the direct evaluator. The compressed
method remains experimental, not a new default.

## Exact compression

Let T insert one ordinary parallel core, L close the outer tangle, and R_s be
the inner tangle for s=U,V. The outer tangles and annular kernels agree exactly
between both sides. Instead of propagating large R_s frontiers, construct the
covectors L_k=L T^k. Their raw support stabilizes at 70 boundary diagrams.

`compile_observables` verifies the full open-boundary polynomial vector identity

    L_5 + chi_4 L_4 + chi_3 L_3 + ... + chi_0 L_0 = 0,

where

    chi(z) = (z-y) product_(r=1,2)
      [z^2 - (A^(4r)+A^(-4r)) y z + y^2 + (A^(4r)-A^(-4r))^2].

This is coefficientwise equality in Z[A^+/-1,x,y], before contraction with any
inner tangle. It proves the invariant covector space without extrapolating from
a finite set of scalar observations. A nonzero exact rational 5x5 minor at
A=2,x=3,y=5 proves that L_0,...,L_4 are independent over Q(A,x,y). Specialization
is used solely as a nonzero-polynomial witness, not to infer a zero identity.

Map any compatible frontier v to z(v)=(L_0 v,...,L_4 v). The verified identity
proves z(Tv)=C z(v), where C is the 5x5 companion matrix (superdiagonal ones,
last row -chi_0,...,-chi_4). Consequently kernel(z) is T-invariant and invisible
to every future closure: it is safe to discard it. This is the observable
quotient of the relevant action, not polynomial-template recognition.

The initial z(R_U), z(R_V) are derived jointly from the saved inner tangles and
one 70x303 Gram pairing. Repeated loop factors are grouped before multiplication.
The five coordinates are built by this one shared projection; no five full
seed diagrams, boundary color sampling, or scalar recurrence guessing occur.
The columns are read from the first coordinate of C^j z(R_s), j=0,...,3.

For each side, the exact specialized Hankel determinant of P_(i+j), 0<=i,j<5,
is nonzero. Along with the proven degree-five relation, this proves the
reachable/observable realization has dimension exactly five for that fixed
unreduced family. It rules out a smaller linear realization over Q(A,x,y), not
all alternative algorithms, a different geometric construction, or savings
available after some separately justified handle-slide quotient.

As before, handle-slide reduction is performed only after the unreduced columns
are obtained. No claim that insertion descends to that quotient is assumed.

## Evidence

- `result.json`: all stages and equality outcomes.
- `observable_certificate.json`, `observable_basis.json`: exact open-state relation
  and rank witness; the relation must vanish or the run stops.
- `reachable_certificates.json`: exact nonzero Hankel determinants for both sides.
- `initial_states.json`, `companion_coefficients.json`: reusable symbolic model.
- `U_matrix.json`, `V_matrix.json`, `columns.json`: constructed answers.
- `comparison.json`: saved baselines and arithmetic for the comparison.
- `source_manifest.json`, `sources_and_inputs.zip`: frozen experiment source and
  necessary saved inputs, with the prior source archive included.
- `process.time`: external whole-process time and OS peak resident memory.

Artifact writes are exclusive and synchronized. A failed experiment cannot
silently overwrite a prior receipt. The input files and stored baselines remain
unchanged. The run script expects an empty result destination; an authorized
future measurement should use a fresh directory rather than deleting receipts.
