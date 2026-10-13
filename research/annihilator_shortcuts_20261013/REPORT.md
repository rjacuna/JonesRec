# Audit of possible shortcuts to stored annihilation — 2026-10-13

## Outcome

I did not establish a new proof that the stored Hhat annihilates C or that
the stored Ahat annihilates J. I found no reviewed theorem that supplies
that conclusion just from the existing classical specialization, order,
integrality and finite-prefix evidence. This is a dated research finding,
not a theorem that no shortcut exists.

The useful distinction is between three routes:

1. **Already justified:** U alone, with its independent slides and framing,
   suffices for the existing H residual-recurrence proof. V is unnecessary
   for that proof. A subsequent exact Habiro transport and Jones residual
   argument can also avoid V, if those separate certificates are completed.
   This was already understood in the prior review; it is not a new result.
2. **A further literature lead:** bottom-tangle word calculations use small
   matrices with Laurent-polynomial entries. They could replace expensive
   geometric expansion, but the map from our marked, framed peripheral
   diagrams and the required relation certificates have not been built.
3. **A tested arithmetic variant, rejected on performance:** specialize
   the skein parameter before moment contraction and reconstruct only the
   final integral Laurent coordinates using proved bounds. It is
   mathematically sound under the existing geometric lemmas, but the
   complete 4_1 calculation was about 110 times slower than the current
   Laurent evaluator. Do not promote or escalate this implementation.

No production evaluator source, existing certificate, production database,
or large-knot checkpoint was changed. No new large-knot contraction was run.
The user's local benchmark limit is 3_1 through 6_1; see MISTAKES sections
9–10. The subsequently started 5_2 trial was a judgment error and was stopped
at the user's direction, without a completed reconstruction or equality check.

## What the existing arguments do and do not give

The audit checked the prior notes on effective holonomicity, specialization
and cokernel torsion, peripheral ideals, inverse Habiro transport, compressed
moments, exceptional recurrence indices, and the October 12 research receipts.
In particular, fewer symbolic states, a new arbitrary cutoff, and repeating
the same rational CRT replay are not new solutions to the recorded bottleneck.

### The residual recurrence is the sufficient certificate

Write D = Hhat C. If an independently certified operator P_C annihilates C,
an Ore common left multiple gives R Hhat = S P_C, and hence R D = 0.
One must then prove the appropriate initial values of D vanish and that the
recurrence propagates them. This is induction, not cancellation of R.
The same argument applies to D = Ahat J after checked Habiro transport.

For R of order r, whose leading coefficient and other denominators are
regular for every index n >= N, independently checking D through N+r-1
suffices to start induction at N. Values before N must also be checked if
the claim includes them. Choosing N requires an exact exceptional-index
argument, not a sampled search for poles. The leading coefficient of Hhat
itself need not be everywhere nonzero for this residual argument.

This is precisely why U-first is useful. It still needs a genuine geometric
U trace, its independent slide reduction and actual initial vector. An
arbitrary finite-rank system with matching small values cannot replace it.
See [the existing review](../../aj/data/u_first_H_and_rental_reviews.md)
and MISTAKES sections 7–8.

### Known AJ results do not identify the proposed quantization

Lê–Tran's AJ theorems relate the specialization of the true recurrence
polynomial to the classical A-polynomial. They do not identify an arbitrary
stored quantum lift having that specialization. Their Remark 0.1 also lists
b(27,17) and b(27,19), the relevant 8_11 presentations, among the exceptions
to their stated coverage for small two-bridge parameters. Lê–Zhang's stronger
character-variety criteria likewise do not prove membership of a specified
quantum operator from its specialization alone.

An elementary counterexample isolates the missing implication. Let f(n)=1,
Lf(n)=f(n+1), Mf(n)=q^n f(n), and fix N,k >= 1. Then

\[
 B=(L-1)+(q-1)^k\prod_{i=0}^{N-1}(M-q^i)
\]

has the same L-order and leading coefficient as the actual minimal
annihilator L-1, agrees with it modulo (q-1)^k, and annihilates f at all
n=0,...,N-1. Nevertheless Bf(n) is nonzero for n >= N over Q(q).
Thus those conditions, without additional proved restrictions, cannot
supply membership. This is a general logical counterexample, not a claim
that the knot candidates are wrong. A finite-dimensional candidate class
with an independently proved injective test map would be extra information.

Freeness of the ambient skein module does not resolve the earlier
specialization issue either: the relevant obstruction is torsion in the
cokernel of the boundary map. Likewise, peripheral-ideal membership implies
a Jones recurrence, but the reverse inclusion and cancellation of extra
operator factors cannot be assumed.

### Other evidence in the user's papers

Garoufalidis–Koutschan explicitly distinguish guessed recurrences and their
classical/symmetry/finite-value checks from an all-color proof. Habiro's
completion and Taylor-expansion injectivity do not make finitely many jets
or finitely many roots of unity sufficient. Masbaum's twist-knot cyclotomic
formulas are an exact summand source where applicable, including useful
small control examples; they do not provide a new formula proving the
stored operators for the non-twist cases under investigation.

The Andersen–Malusà paper concerns the Teichmüller TQFT invariant. Its
annihilation results require an additional identification before they can
be used for our colored Jones sequence. Numerical homotopy continuation,
the classical FFT calculation, and classical character varieties do not
by themselves prove an identity in the generic quantum Ore algebra.

The copied sources, exact versions and dates are indexed in
[literature/README.md](../../literature/README.md).

## Routes from additional literature

### Bottom-tangle word arithmetic: worth keeping as a research lead

[Murakami–van der Veen, arXiv:2402.06891v2](https://arxiv.org/abs/2402.06891v2),
Sections 5.1–5.2, give a four-element one-ribbon basis over the polynomial
trace algebra and explicit 4-by-4 right-action matrices. Sections 4.5–4.8
describe peripheral action and the passage to recurrences. This is not a
rank-four assertion for the localized knot exterior. The quotient relations
and peripheral diagram must still be identified. Theorem 5's proof sketch
ends by stating the required kernel equality; I have not independently
filled that step. This preprint is a lead, not an accepted new certificate.

Here is a small exact algebraic observation from the displayed matrices.
For the two generator matrices A_i and meridian traces x_i, direct symbolic
multiplication verifies

\[
 A_i^2+t^{-2}x_i A_i+t^{-4}I=0,
 \qquad A_i^{-1}=-t^4 A_i-t^2x_i I.
\]

Both identities were checked over a Laurent-polynomial ring. Consequently,
positive and negative generator words can be multiplied without introducing
general rational-function denominators at this local stage. This is a
different possible advantage from merely reducing the number of fusion
states. It does not bound the number of polynomial terms or the eventual
elimination cost.

My proposed application, not an implemented consequence of the paper, is
to compile the actual marked peripheral tangle into these word operations
and produce a target-specific relation certificate. The unresolved work is
substantial: prove the framing and meridian/longitude conventions agree,
justify the relation module used, implement the induced boundary action,
and show the target residual is an explicit combination of valid relations.
An ordinary knot isotopy or the classical group word is insufficient.
Doing that could bypass full U,V construction; merely knowing the small
matrices does not.

### Diagrammatic telescoping: a valid bypass with the hard step still present

[Detcherry–Garoufalidis, arXiv:1903.01732v1](https://arxiv.org/abs/1903.01732v1),
Proposition 3.2 and Section 4.2, make the certificate route explicit. For
the diagrammatic summand F, a verified identity

\[
 \widehat A F=\sum_i(E_{k_i}-1)(G_iF)
\]

with justified summation boundaries proves the desired recurrence without
U or V. One can search for the supplied target rather than an unknown
minimal recurrence. Their Theorem 1.1 concerns a certificate recurrence;
its equality with the minimal recurrence is posed as a question, so it
does not supply our missing identity. This is consistent with the existing
certificate-search failures: a failed bounded ansatz disproves that ansatz,
not the existence of a certificate. I constructed no new G_i.

### Recent triangulation work: the Jones bridge is explicitly deferred

[Brown–Jordan, arXiv:2505.14836v1](https://arxiv.org/abs/2505.14836v1),
Theorem 1.6, gives elimination for a localized parabolic quantum A-ideal.
The introduction explicitly defers its relation to colored Jones
difference equations to future work. Moreover the localized ideal contains
the original ideal; membership in the larger ideal cannot be pulled back
without an additional argument. It is not a present certificate for Ahat J.

**Performance recheck after the user's objection:** Remark 1.7 explicitly
uses noncommutative Gröbner-basis methods, and Section 1.4 identifies variable
elimination as the expensive step. The reported minutes for 11 tetrahedra
refer to constructing the input ideals, not finishing elimination.
[Dimofte, Section 5.2](https://arxiv.org/html/1102.4847v3) likewise requires
left-ideal elimination in a q-commuting algebra and discusses Gröbner bases.
Neither source establishes a speedup for our computation. The approach
remains mathematically meaningful, but is rejected here as a proposed
performance improvement; no implementation or benchmark is warranted.

## Finite-parameter reconstruction: proof and measured failure

### What differs from the earlier unsuccessful modular experiments

The October 12 shared-moment CRT kept A symbolic in GF(p)(A). This test
instead evaluates A=alpha in GF(p) before contraction. Intermediate moments
are polynomials in the channel marker w with finite-field coefficients,
so they cannot develop large rational functions in A. One private cache
context is shared by all coordinate nodes at a fixed (p,alpha), and is
discarded before changing alpha.

Only the final integral Laurent coordinate polynomials are reconstructed.
Intermediate colored moments need not be Laurent or integral. In
particular, arbitrary fixed-parameter spot checks remain diagnostics; the
proof below requires the complete bounded reconstruction, which is an
additional ingredient absent from the earlier caution in MISTAKES section 7.

### Explicit bounds

For an ordinary-core column, use the independently compiled uncolored
smoothing diagram. Let c be its remaining crossing count, l0 its initial
trivial-loop count, and F its recorded simplification/framing factor.
Let f_min,f_max be the smallest/largest A exponents in F, and B its
integer coefficient l1 mass. A complete smoothing has at most 2c
edge-carrying loops. Its crossing weights have exponents between -c and c;
each trivial loop contributes -(A^2+A^-2). Essential loops contribute
skein variables and no A powers. Thus every output coefficient has support
inside

\[
 [L,U]=[f_{\min}-5c-2l_0,\ f_{\max}+5c+2l_0]
\]

and absolute integer coefficient bound

\[
 H=2^{3c+l_0}B.
\]

The height is the existing cancellation-free bound, not an estimate from
the observed answer. Identifying x'=x can merge terms but cannot increase
the l1 bound. Annular color j is obtained from ordinary powers by

\[
 S_j(y)=\sum_{k=0}^{\lfloor j/2\rfloor}(-1)^k
 {j-k\choose k}y^{j-2k}.
\]

Take the union of the corresponding support intervals and the binomially
weighted sum of heights. If all factors and crossing counts force one
A-exponent parity, write the result as A^L g(A^2) to halve the interpolation
degree. The prototype uses only this proved parity reduction, not guessed
sparsity or the support of a candidate answer.

### Deterministic reconstruction lemma

At each accepted parameter alpha, evaluate all nodes in the existing proved
X=x^2,y support envelope. Reject a parameter whenever a local fusion or
coordinate-interpolation denominator vanishes. Interpolate the complete
coordinate polynomial over GF(p). For each coefficient, multiply by
alpha^(-L) and interpolate in alpha, or alpha^2 when the parity argument
applies. Use D+1 distinct interpolation nodes for the proved degree D.

This determines every Laurent coefficient modulo p. Combine distinct
primes until their product M exceeds 2H for every requested column. The
integer coefficient in [-H,H] is then unique. A coefficient missing from
every fiber is also certified zero, since a nonzero multiple of M cannot
lie in that interval. No expensive QQ(A) contraction is needed for this
uniqueness argument. The independent exact Laurent comparison in the
pilot is additional regression evidence.

As with the earlier backend, the proof relies on the established geometric
identification of the moment diagram with the uncolored peripheral diagram,
the cut-support lemma, and valid local recoupling identities. Modular
arithmetic does not independently prove those geometric premises. A few
successful fibers do not establish generic annihilation. To apply a
similar idea directly to Ahat(empty), one would need proved bounds for the
cleared final residual and its denominators, and must preserve the
semilinear coefficient shifts in every longitude action.

### Complete measurements

These are full required **U coordinate columns before slide reduction**,
including compilation, all parameter and coordinate nodes, all primes,
interpolation and CRT. They are not timings of an H/A certificate, a full
U,V build, or durable production checkpointing. Sage startup is excluded
from both timed implementations. All outputs agree exactly with the
existing Laurent evaluator after x'=x.

| Knot | Annular colors | Primes | Parameter nodes per prime | Coordinate nodes | Contractions | Reconstruction | Laurent reference | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3_1 | 0–1 | 2 | 91 | 17 | 3,094 | 5.792 s | 0.121 s | 47.8x slower |
| 4_1 | 0–2 | 4 | 156 | 18 | 11,232 | 25.194 s | 0.229 s | 110.0x slower |

The 4_1 result rejects this prototype as a practical optimization. There is
no evidence here that it improves memory sufficiently to justify the time
cost, and peak memory was not measured. No large-knot feasibility inference
is justified. The user correctly required stopping at 4_1; the incomplete
5_2 prime timings are retained only as interruption provenance, not as a
completed benchmark or proof. Do not restart that trial.

Further performance work would need a material change addressing the
number of evaluations, such as substantially tighter proved support/height
bounds or a different amortized evaluator. Those are unimplemented ideas,
not demonstrated improvements. No additional benchmark is warranted merely
because a larger knot is available.

## Artifacts and reproducibility

- [finite_parameter_pilot.py](finite_parameter_pilot.py): isolated research
  code with an explicit small-knot allowlist; not installed in the producer.
- [3_1 receipt](finite_parameter_receipt_3_1.json) and
  [4_1 receipt](finite_parameter_receipt_4_1.json): bounds, nodes, timings,
  final polynomials, source hashes and exact-comparison status.
- [5_2 stop record](five_two_stopped.json): incomplete, exit 143.
- [source_snapshots/](source_snapshots/): pilot versions by SHA-256.
  The cache/field helper is copied into
  [supporting_source/prototype.py](supporting_source/prototype.py).
- [library verification](library_verification.json): all 19 user-source
  PDFs accounted for, byte-identical copies, 22 total PDFs with hashes.

For reproduction only, the script can use
`PYTHONPATH=twobridge:research/annihilator_shortcuts_20261013/supporting_source`
with `sage -python research/annihilator_shortcuts_20261013/finite_parameter_pilot.py 4_1`
from the repository root. This is a recorded command, not a recommendation
to repeat the rejected benchmark. The current script matches the 4_1
source hash; the original trefoil version is preserved in source_snapshots.

## Subsequent implementation of the code-review findings

After this mathematical audit, the user authorized the earlier bug fixes
and optimizations. Restart identity, parallel result lifetime, pinned H/A
revision handoff, and the unnecessary H-leading nonvanishing restriction
are now fixed and tested. See
[the implementation record](../../aj/data/review_fixes_20261013.md).
The audit's earlier statement about unchanged production sources describes
the research phase, before that separate implementation request.
