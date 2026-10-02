# Constructive annihilator certification

## Current generic certificate audit and parallel search (2026-10-02)

The active experiments use two search lanes: actual braid-source 8_11 and
other knots ordered by collapsed source complexity. The older compact and
reference-recurrence examples below are historical restricted interfaces;
they do not establish actual Jones AnnAll or a certificate for every knot.
See CERTIFICATE_LEAN_AUDIT.md for the current proof/artifact contract.

Ore.FiniteSumCertificate now assembles a fixed PolyAction operator from an
actual finite-lattice source, proved flux support and an exact local
divergence. Ore.MovingBoundary retains short shifted upper tails when an
interior rational flux is not regular at support creation. Neither assumes
a scalar annihilator or a residual recurrence. Both build kernel-only.

For 5_2, the actual channel source equality, interior forward transitions,
outer scalar ratios, and all-color short-tail normalization are now proved
in Lean. Upper-boundary rational algebra has passed; the four generated
interior identities and their semantic linkage remain unfinished. For 8_11,
the current support-simplified source has seven summation variables rather
than the earlier twelve-variable checkpoint. No actual fixed-Ahat AnnAll
certificate is complete for either knot.

## Direct fixed-Ahat certification (2026-10-02)

The current requested order is 5_2 Ahat, then 8_11 Ahat only. A direct
source-sum identity can bypass the numerical budget. Keep the reconstructed
operator fixed: search only for summation fluxes, then prove their algebra,
finite support, boundaries and identification with the actual knot source.

`state_telescoping.py` reduces one summation against a source-derived vector
state. Its transition is a component identity that must be independently
proved; it is not an assumed annihilator for J or a guessed residual.
`TwistInner.inner_recurrence` proves the 5_2 pilot's Gaussian component law
from its finite sum, including endpoints, using only standard Lean axioms.

Replay the fixed order-four, 262-term Ahat pilot:

```
sage -python aj/bench/ahat_52_symbolic.py --emit-lean
sage -python aj/bench/ahat_source_audit.py
```

The exact 19x12 state-flux solve takes about 0.31 seconds. Both flux
coordinates and the bottom cancellation export to kernel-checked Lean
algebra. The actual plat-to-compact-sum identification and outer finite-sum
assembly are unfinished; no actual-knot AnnAll theorem is claimed.

For 8_11, the stored Ahat has order13 and 457100 terms. Source run fusion
reduces 20 summation variables to12, with support guards retained, by the
recoupling inverse law behind `SigmaPower.sigma_pow`. The Python source
compiler itself is not yet identified with Lean's formal source. Formal
`PlatSources.p52_source` and `p811_source` identify their respective Lean
finite sources with Jones for every color. These do not assert annihilation.

## Governing correction (2026-10-02)

Update: JonesQuantitativeBudget now proves the source-budget bridge for every
plat knot; JonesBudget89 instantiates the stored 8_9 presentation. ahat_budget.py
extracts its operator and presentation data. The exact formal cutoff expression
is available, but its source-budget numerical fields have not been evaluated
or efficiently majorized. Keep that task separate from proving actual samples
and the stored candidate's coefficient bounds. No second recurrence is needed.

The generic certifier must derive a quantitative source budget from the
constructive presentation and use GuessedOperatorBudget.candidate_annihilates_iff_windows.
It must not require an externally supplied reference annihilator or a
separately reconstructed residual recurrence. The existential residual
recurrence belongs inside the cutoff proof. Finish the actual knot
presentation-to-budget bridge, then check the finite prefix through its
candidate-dependent cutoff. The supplied-recurrence Lean wrappers and
standalone candidate exporter have been deleted. The source-derived finite
state examples below are restricted examples, not completion of that bridge.

The candidate is an arbitrary Ore operator G, not necessarily a right factor
of any supplied operator. Notation is (Q F)(N)=q^N F(N), (E F)(N)=F(N+1).
The current concrete arithmetic is over Q(q), with integer Laurent sequence
values and polynomial-in-Q/Laurent-in-q operators after denominator clearing.

## Verified finite-state special case

```
sage -python aj/holonomic_state.py aj/examples/ann_constructed.json \
  --lean /tmp/ConstructedAnn.lean --check-lean
```

Input is a finite-state definition v(N+1)=M(q,q^N)v(N), F(N)=c(q,q^N)v(N),
with initial vector v(0). Its JSON DSL supports `hypergeometric`, `state`,
`sum`, `product` (termwise), `shift`, `weight`, and `prefix_sum` (sum over k<N).
Scalar rows are [Q-degree,q-exponent,integer coefficient]; candidate rows
are [E-order,Q-degree,q-exponent,integer coefficient]. A zero initial
hypergeometric component is allowed; an empty list denotes scalar zero.

The producer computes shifted readout rows by r_(i+1)=sigma(r_i) M. A linear
dependence over Q(q,Q), with denominators cleared, yields P F=0. Lean checks
all row identities and derives the recurrence from the recursive state
definition. It then constructs T G=U P by reducing E^i G modulo P and finding
a linear dependence of the remainders. This works for ANY nonzero candidate,
including those of greater order than P. No factor-search completeness is
assumed. Dimension gives ord(T)<=ord(P).

The symbolic singularity bound and residual windows are then checked. The
values come from the state definition, and Lean verifies them against that
definition. The final theorem `certified` has NO scalar recurrence or
sequence-value hypotheses. It proves G belongs to Ann(F) in the repository's
germ semantics. When the finite prefix also vanishes (including an empty prefix),
`certified_pointwise` proves all-index annihilation. The producer sets its starting index past
both end-coefficient singularities of T (and accounts for its initial E power)
to avoid rejecting an eventually-zero residual just because of its prefix.
A failed window is currently a reported diagnostic, not an exported Lean
nonmembership theorem.

The example uses M=diag(q,2), v(0)=(1,0), c=(1,1). The state-row computation
produces P=(E-2)(E-q), while the candidate is G=(E-1)(E-q). Here G does NOT
right-divide P; the producer finds (E-2)G=(E-1)P and proves its one residual
window is zero. The kernel proves the result from the state definition.

## Conditional reference-recurrence interface, not the generic certifier

```
sage -python aj/ann_cert.py input.json --lean /tmp/Ann.lean --check-lean
```

Input supplies P, G, optional exact `values`, and `valid_from`. Without enough
values, the output lists the exact indices needed. The generated proof retains
the reference recurrence and supplied-value premises. This interface accepts
any nonzero polynomial/Laurent reference recurrence, including one obtained
by a different constructive holonomic backend. It must NOT be presented as
an unconditional certificate for a merely guessed P. `holonomic_state.py`
discharges these premises for its defined sequences.

## Formal interfaces

* `Ore/StateSequence.lean`: finite-state definition, shifted-row semantics,
  and the scalar recurrence obtained from a row dependence.
* `Ore/PolyAction.lean`, `ZeroWindow.lean`, `SingularWindow.lean`: composition,
  residual propagation, and symbolic-q regularity.
* `Ore/Telescoping.lean`: a finite telescoping certificate, with explicit
  common support and boundary obligations, yields a recurrence. Combined
  with a regular leading coefficient and enough zero values, it proves
  the sum vanishes. This is the interface for a future multisum backend;
  the separate bounded producer `telescoping.py` now searches rational
  certificates; its output still has explicit specialization/support obligations.

All are kernel proofs; no native_decide/ofReduceBool is used. Test sources
print the axioms of the final theorem.

## Scope still outstanding

This is a working constructive certifier for the supported state descriptions,
plus the generic reference-recurrence interface. It is NOT yet an automatic
certifier for every possible presentation of a q-holonomic sequence.

In particular: the concrete state exporter currently excludes rational-in-Q
transition matrices and nonintegral Laurent sample values. Complete multivariate creative
telescoping certificate generation, conversion of knot braid/plat state sums,
their boundary/support proofs, and their identification with J or C remain
unimplemented. The finite-sum theorem is the checked interface for that work.
A black-box evaluator with only a promise of q-holonomicity cannot serve as
an unconditional backend. The constructive CLI handles the zero candidate by the universal zero-action
theorem; the lower-level reference CLI currently expects a nonzero candidate.

## Validation

```
sage -python aj/test_ann_cert.py
sage -python lean/gen/reduction/ann_pilots.py
python3 aj/test_ann_cert_lean.py
```

Pilots cover a genuine residual window, prefix sums, termwise products,
weighted shifts, Laurent coefficients, Fibonacci, and a nonzero finite prefix
whose germ is zero. Negative controls alter the transition matrix, initial
state, or common-multiple identity; Lean must reject each one.

## Why telescoping applies to knots

Neither J_K nor C_K is assumed to be a single q-hypergeometric term. The
object telescoped is a summand in a presentation, not the resulting sequence.
Garoufalidis–Le, *The colored Jones function is q-holonomic*, Proposition 3.7,
constructs J_K as a multisum of a q-proper hypergeometric term from a braid
word. Section 4 expresses C_K as a finite sum of J_K against an explicit
q-proper hypergeometric inverse-transform kernel. Substituting the state sum
for J_K supplies a nested constructive presentation for C_K; the repository's
normalisation and index shifts must be matched before using it.
https://people.mpim-bonn.mpg.de/stavros/publications/holonomic.pdf

More broadly, finite-support summation preserves multivariate q-holonomicity
(Garoufalidis–Le, *A survey of q-holonomic functions*, Theorem 5.3). This is
not restricted to hypergeometric terms. A computational holonomic elimination
backend requires annihilating-system data and support/boundary proofs; a
black-box promise does not provide those. Bare multivariate q-hypergeometric
shift ratios should not be used as an unconditional termination guarantee.
https://ems.press/content/serial-article-files/44334?nt=1

The current Telescoping.lean lemma is only the soundness theorem for supplied
certificates. It is not an existence or termination proof for their search,
and the full knot state-sum backend is not implemented yet.


## Bounded telescoping producer and figure-eight pilot

```
sage -python aj/telescoping.py aj/examples/telescoping_figure_eight.json \
  --output out/telescoping/figure_eight.json \
  --lean lean/JonesRec/Ore/Check/Ann/FigureEightAlgebra.lean --check-lean
sage -python aj/test_telescoping.py
sage -python aj/test_telescoping_lean.py
sage -python lean/gen/reduction/telescoping_pilot.py --braid
```

The input provides rational shift ratios of a bivariate term, a telescoper
order, and a finite certificate-degree range. Rational functions use sparse
polynomial numerator/denominator rows `[q_degree,Q_degree,V_degree,coefficient]`;
V represents q^k for the summation variable. No expression strings are evaluated.
`search` checks commuting ratios and solves a finite linear system over Q(q,Q).
An exhausted ansatz makes no nonexistence or termination claim. The output
status is deliberately `algebraic_certificate`, not annihilator certification.

For t(N,k)=product(j=1..k)(q^N+q^(-N)-q^j-q^(-j)), the producer finds an order-2
inhomogeneous telescope. It anchors the certificate at t(N+2,k), avoiding
division by t(N,k) at k=N. The common upper endpoint is N+2, where the anchor
vanishes. At k=0 the boundary is nonzero. `homogenize` applies
(h E - sigma(h)) to A when A F=h; it does not silently discard that endpoint.
`Telescoping.lean` now proves the inhomogeneous finite-sum identity and the
boundary homogenization rule in addition to the homogeneous specialization.

The generated `FigureEightAlgebra.lean` proves the rational telescoping
identity with explicit nonzero-denominator hypotheses. Its axiom audit is
propext, Classical.choice, Quot.sound only. The proof does NOT discharge
specialization, support, endpoints, or identification with J. Tests check
shift identities even where the original term vanishes, both endpoints,
and the resulting homogeneous recurrence on exact finite sums.

The order-3 homogenized operator is exactly proportional over Q(q,Q) to the
stored reconstructed `out/qholo/4_1_ahat.json` after shifting N=n+1, the
repository's color convention. This comparison is exact Sage algebra.
The sum also matches the independent braid evaluator for colors 1–4 with
q=A^(-4) and division by [N]. These finite tests are NOT the all-color bridge.

Remaining work is precise: formalize the total summand shift/support laws,
prove its identification with the braid invariant for all colors, then connect
those proofs to the residual-window checker. Arbitrary knots further require
the braid/plat-to-multisum translation and multivariate elimination. The
suspected nonminimal Habiro operators still need generic lifting and initial
annihilation; the new pilot does not certify them.

## Plat sources and lessons audit (2026-10-01)

The primary presentation tests are now 8_9 and 8_13. `knot_sum.py` compiles
braid/standard-plat words to finite recoupling sums; `knot_hypergeom.py`
retains support guards, factorial factors and shift ratios. Its unit-lattice
conversion rejects unsupported parity classes. The generated sources have
20 and 24 summed variables respectively. Small exact evaluations agree with
the independent engine, including a symbolic-A check for 8_9 at color 2.

`Ore/PlatSource.lean` proves an all-color direct finite-sum presentation of
the existing Lean plat engine; `Check/Ann/PlatSources.lean` instantiates 8_9
and 8_13. This does NOT identify the Python recoupling AST with that Lean
presentation: the translation proof remains a dependency. `HabiroTerm.lean`
proves cleared shifts, support and sum extension for the universal Habiro
kernel. None of these theorems assumes the guessed recurrence.

### Sources read and consequences

Older research entries are not mathematical proofs merely because they use
the words "certified", "minimal", or "AJ holds".

| Source | Lesson applied here |
|---|---|
| `NOTES.md` §§10–11; `out/casmin/orestudy/guess.md` | Keep modular discovery, sparse support and measured normalization. A line kernel in a bounded box does not establish minimal order. |
| `out/casmin/orestudy/eff.md`; `eff/fastpoly.py` | Dense rational nullspaces and expanded scalar operators were measured bottlenecks. The banded coefficient equation is reusable, but the prototype explicitly falls back for nonempty RHS; it cannot simply replace this telescoping solve. |
| `aj/qhsolve.py`: `best_reference`, `clear_denominator`, `extract_one` | Check witness ratios at held-out points. Failed reconstruction means unknown complexity, not a monomial reference. Do not widen forever when normalization is the problem. |
| `aj/ore_patch.py`; `out/casmin/orestudy/work/FIX.md` | Empty package output is not automatically a complete exclusion. The factor patch is restricted to q=2,3,5; it does not repair symbolic-q rational solutions. Germ nonvanishing needs the trailing-coefficient condition. |
| [apoly July 2](../../apoly/JournalEntry(2026-07-02).md), [July 6](../../apoly/JournalEntry(2026-07-06).md) | Read corrections chronologically: July 6 retracts sufficiency of 14 values for 8_5 and the claim that recovered 6_2 coefficients exceed 10^9. Lower order can require higher Q-degree (6_3: C order 5→4; A order 8→7). |
| [apoly extractor](../../apoly/Jones%20Recurrence/aj_reconstruction/scripts/ahat_extract.py) | A canonical kernel slice introduces a reference-minor denominator. Collect witnesses across generators and verify off-node; reconstruction at its own nodes is vacuous. |
| [apoly architecture](../../apoly/Jones%20Recurrence/ARCHITECTURE.md), [BENCH1](../../apoly/Jones%20Recurrence/BENCH1.md), [FFT note](../../apoly/Jones%20Recurrence/FFT_TO_VANDERMONDE.md) | Symbolic lifting can destroy color-specific pruning and cause expression growth. Use finite fields; do not restart floating SVD recovery. The FFT note's coefficient-height claim is superseded by July 6. |
| [Mathematica brief](../../apoly/Jones%20Recurrence/Brief_Mathematica_6_3.md); installed ore_algebra sources | `ideal.ct` lacks q-shift elimination; `rational_solutions` is a separate univariate facility. A local rational identity still needs support, specialization and boundary proofs. |

The July 6 assertion that a q-hypergeometric summand is equivalent to an
order-one recurrence for its SUM is false: the 5_2 C benchmark gives an
order-two sum handled by qZeil. Retain the measured blowup lesson, not that
equivalence. Likewise finite Laurent extension and AJ-slice agreement are
filters, not proofs of all-index annihilation or minimality.

### Distinguish the denominator problems

A normalization denominator lives in retained parameters and comes from a
kernel coordinate or reference minor. Held-out Cauchy interpolation addresses
this. A certificate denominator bounds poles in the summed variable V of b
in `rho(V) b(A V) - b(V) = sum_i a_i rel_i(V)`. The lcm of denominators of
rel_i is only a trial choice, not a bound on b. A complete rational-solution
method must handle shift orbits, special factors at V=0 and the RHS.

The installed q-operator `_denominator_bound` attempts `R(u)` on a
Factorization. The exploratory workaround `u.expand()` fixes that coercion
only; it does not establish completeness of the symbolic-parameter bounds.
No installed package was patched. The empty solve remains inconclusive.

### Revised search order and measured result

`multitelescoping.Problem.probe` specializes retained parameters modulo a
prime BEFORE building the certificate matrix. It reports total kernel
dimension, certificate-only dimension and their difference (projection onto
telescoper coefficients). These are diagnostics. A zero projected dimension
at a special point is not promoted to generic nonexistence; a q=1 regression
exercises exactly that failure mode.

```
sage -python aj/bench/probe_local_telescoping.py --knot 8_9
sage -python aj/bench/probe_local_telescoping.py --knot 5_2
sage -python aj/test_multitelescoping.py
```

For the generated 8_9 component (outer e17, summed z18), both retained-parameter
points modulo 8388593 found a one-dimensional telescoper projection at order
3, numerator degree 32, with the relative denominator of degree 24. Each
probe took about 0.16 s. Order-two trials, including the enlarged denominator
and numerator degree 40, had projection zero at both points. This identifies
a promising ansatz, NOT a generic certificate; no all-index claim follows.
Results are saved in `out/holonomic_source/8_9_local_probes.jsonl`.

Next: exploit local factorial/shift-orbit data, reconstruct only promising
modular profiles with consistent normalization, and verify identities exactly.
Prefer reusable local recoupling identities and small systems to whole-knot
flattened elimination. Carry every boundary contribution, including apparent
poles at zero summands. Source identification, boundary closure and recurrence
regularity must precede application of the residual-window theorem.

### 5_2 benchmark scope

Replay inputs/results: `out/profiles/5_2/`; Sage replay:
`aj/bench/profile_52.py`. Timings exclude package startup. On 32 supplied
exact C-values, warm JonesRec took 0.030–0.031 s, ore_algebra 0.135–0.137 s;
both matched the stored seven-term order-two operator exactly (about 4.5x).
Given the short Habiro summand, qZeil took 0.0056 s and HolonomicFunctions
0.068 s. These bypass presentation compilation and do not produce Lean proofs.
On an explicit local shift ideal generated from the 5_2 plat, HF hit the
60 s cap (60.16 s, max memory about 549 MB). Automatic expression recognition
failed before elimination. This does not justify a blanket speed claim or
replacement of the JonesRec pipeline. A separate double-sum J experiment
returned an order-three telescoper with unresolved boundary, not a certified
homogeneous replacement for the stored order-four Ahat.


### Genericity, effective knot input, and the H-source (2026-10-01)

The user supplies a braid/plat presentation and a candidate operator, not an
additional independently known Jones recurrence. Constructing a certified
holonomic description from that presentation is the producer's responsibility.
Garoufalidis–Lê, *The colored Jones function is q-holonomic*, Theorem 2 and
§§4–5, explicitly make holonomicity effective and also cover the cyclotomic
sequence. Source: https://people.mpim-bonn.mpg.de/stavros/publications/printed/the_colored_jones_polynomial_is_qholonomic.pdf
This is the mathematical basis for the requested algorithm, not a reason to
ask the user to provide an already-certified recurrence. The theorem does not
certify an arbitrary guessed operator merely by naming it: use the effective
construction for its residual, then compute the sufficient window.

The generic interface is a constructive sequence presentation plus arbitrary
G in Q(q,Q)[E; sigma], sigma(Q)=q Q, with Q F(n)=q^n F(n). A proved scalar
recurrence, a proved finite-state system, or a supported holonomic multisum
can supply the presentation. The algebraic residual backend constructs
T G = U P without a right-factor hypothesis. Knot words and inverse Habiro
transforms belong in adapters, not the operator algorithm. The concrete state
exporter currently accepts Laurent-q, polynomial-Q matrices; this restriction
is not a claim to handle every q-holonomic presentation already.

`HabiroInverse.lean` now proves triangular inversion for arbitrary sequences,
then specializes to nodes q^(i+1)+q^(-i-1). It proves denominator nonvanishing,
zero support outside i<=k, and the cleared k-shift identity. No guessed
recurrence is used. `HabiroSource.lean` connects this to the formal plat Jones
source and proves the general certificate-to-recurrence implication. Its
local-certificate and endpoint hypotheses still need concrete discharge.

`habiro_source.py` compiles the inverse transform of a general presentation.
Three tests check its inverse weights, finite values on 5_2/8_9/8_13, and
compatible shift ratios. The factorial-weight formula and Python expression
compiler still need identification with the formal source for all indices;
finite tests are not that identification proof.

The generic multivariate producer now supports modular projection witnesses,
fraction-free and triangular certificate solving, and exact restoration of
summation-independent factors. Seven arithmetic tests pass, including pole
rejection, specialization rank drop, column permutation, refusal of a
nontriangular solve, and multivariate gauge restoration. The measured 8_9
H-source local elimination (outer e17, summed z18) has an exact order-3
certificate: triangular solving took 114.045 seconds. Exact substitution
succeeds both on the active term and the restored original term. Replay:
`sage -python aj/bench/hhat_local_certificate.py`.
This order is for one internal elimination, NOT the order of Hhat on C.
Artifacts: `out/holonomic_source/8_9_H_{active,local}_certificate.sobj`.

The state certifier now checks the finite prefix separately from its proved
zero tail. If both vanish it emits `certified_pointwise`; otherwise it reports
`prefix_nonzero_indices` and emits only the germ theorem. The generated
`Check/Ann/SingularPrefix.lean` proves the positive singular case with standard
axioms only; finite-support counterexamples remain non-pointwise. This matters
for arbitrary operators, including scalar candidates and operators with
singular leading/trailing coefficients.

Remaining Hhat obligations: kernel-check the large local algebra artifact;
prove its boundary/singular specializations; carry out the other eliminations;
connect the generated source to the formal source; only then apply the residual
window theorem to the reconstructed Hhat and its proposed factors. No global
8_9 Hhat annihilation or minimality claim is made by these local artifacts.

The independent rational exporter accepts arbitrary numbers of retained and
summed variables over QQ, flattens the coefficient-field tower without
specialization, and emits a theorem with explicit nonzero-denominator
hypotheses. Four tests pass, including Lean acceptance and corruption rejection
in one and three variables. Factor preservation and balanced sums reduce the
8_9 local source from 269,013 to 58,445 bytes. Replay without repeating search:

```
sage -python aj/bench/hhat_local_certificate.py --reuse --lean /tmp/H89LocalAlgebra.lean
sage -python aj/test_rational_identity.py --lean
sage -python aj/test_ann_cert.py
```

The replay regenerates the identical Lean source and rechecks restoration to
the original term. It exposed and fixed a Sage univariate/multivariate API
difference in gauge transport; a regression now covers both. The generic state
suite has eight tests, including an arbitrary order-five candidate on a zero
sequence with an order-zero source recurrence; that degenerate case was also
kernel checked. These checks do not discharge the H-source boundary obligations.


### History audit: reuse the completed recoupling proofs (2026-10-01)

Reading only `Engine/RowRecurrence.lean` gave an incomplete picture of the
available premises. Commit `068588e` already proves `QSeries.racah_rec` by a
term certificate and `racG_zero`/`racG_top`; `35bddb8` covers the a=0 row.
Commit `f710fac` (v1.10.0) proves `sixjFacts_of_generic` and
`sixjRec_eq_generic`, discharging the abstract row-recurrence interface from
genericity. Thus these local recurrence/boundary facts are available already.
The compiler still needs the appropriate parameter/prefactor identification;
this history does NOT by itself close the global Hhat recurrence. Prefer that
bridge to rediscovering a known Racah recurrence with a larger rational ansatz.

Commit `c4ea3ee` (v1.30.0) introduced `Ore/ListPoly.lean`'s proved Kronecker
checks precisely to avoid large expanded polynomial proofs. The direct
`ring` encoding of the 8_9 local algebra was interrupted after substantial
runtime and memory use; its source is an unverified experiment, excluded from
the versioned milestones. Small exported identities are kernel checked. Reuse
or extend the existing bounded Kronecker checker for large identities instead
of treating the expanded proof as the production verification path.


### Bound-only decision strategy: subagent design review (2026-10-01)

Status: proposed mathematical strategy, independently reviewed by three agents;
the new bounded-minor and quantitative summation theorems are NOT yet formalized.
The requested executable interface computes N from the source presentation and
G, then decides pointwise annihilation by exact residual evaluations at 0..N-1.
It must not require computing a second scalar annihilator first.

Input contract: an effective structural presentation over symbolic q with exact
computable values, not an evaluator plus a bare promise of q-holonomicity.
No uniform evaluator-only algorithm exists: for a machine M, let F_M(n) be 1
if M halts within n steps and 0 otherwise. Every such sequence is q-holonomic;
if its first jump is at t>=1 then (Q-q^(t-1))(E-1)F_M=0, and otherwise F_M=0.
A sufficient initial bound for G=1, followed by evaluation of that prefix,
would decide nonhalting. Knot presentations supply more structure and are not
excluded by this obstruction.

**Concrete first theorem (polynomial finite-state presentations).** Let
v(n+1)=M(q,q^n)v(n), F(n)=c(q,q^n)v(n), with fixed state dimension d,
Laurent-q/polynomial-Q entries, and a proved interpretation as F. For arbitrary
polynomial Ore G, form or bound its residual readout h so that GF(n)=h(q,q^n)v(n).
No annihilation of GF is assumed. Let w_h,w_M be uniform q-exponent spans across
all entries, and j_h,j_M their maximum Q-degrees. Set

    D_t = w_h + t*w_M + t*j_h + j_M*t*(t-1)/2
    B   = sum(t=0..d-1) D_t
        = d*w_h + (w_M+j_h)*d*(d-1)/2 + j_M*d*(d-1)*(d-2)/6
    N   = B + d + 1.

Then GF(n)=0 for every n<N implies GF=0 at every index. These are residual
windows; evaluating them may require F through index N-1+ord(G).

Proof obligation: shifted readout rows r_t=σ^t(h)σ^(t-1)(M)...M have q-span
at most D_t. The first dependent prefix has order r<=d; a nonzero column
minor of rows r_0,...,r_(r-1) is the leading coefficient of a Cramer relation.
Its q-span is at most B, so it cannot vanish at Q=q^n for n>B. Existing
zero-window induction then applies. The relation is used existentially in the
proof. The executable N computation uses only support bounds: no kernel vector,
minor determinant, P, or T is computed. Handle a zero readout and d=0 directly.
Support boxes for h can be propagated from G,c,M without expanding matrix products.

Rational-state extension: write M=B0/D and h=a/e. Past a computable onset s
where D(q,q^n) and e(q,q^n) are nonzero, scale the state by the product of D
along its trajectory. The scaled transition is B0 and its readout a differs
from GF by a nonzero scalar. Apply the polynomial bound to B0,a, using
N=max(s,B+1)+d and checking the full prefix. Pointwise action at any candidate
coefficient poles must be defined explicitly; start with polynomial candidates.

Lean dependency plan: SupportBox (support propagation and Laurent normalization)
-> BoundedMinor (independent rows admit a nonzero column minor, Cramer dependence,
determinant support bound) -> StateWindow -> RationalStateWindow -> WindowDecision.
Reuse StateSequence.row_represents, SingularWindow and ZeroWindow. The primary
new proof is BoundedMinor, not another propagation lemma.

**Generic holonomic/multisum extension.** A possible terminating fallback searches
source-derived certificate spaces only for positive projection onto recurrence
coordinates. For coefficient matrix [A|C], the criterion is
cols(A) > rank([A|C])-rank(C). If the cleared matrix entries have q-degree at most delta and its rank is rho,
Cramer minors provide a nonzero output relation whose coefficients have degree
at most rho*delta. With output E-order bound R, a safe prefix length is
max(sourceOnset,rho*delta+1)+R. Thus rank and degree bounds prove existence
of the required recurrence without recovering its coefficients.
Soundness requires a proved source identity, every boundary contribution, and
quantified handling of specialization poles. Termination requires a complete
presentation/elimination theorem; the current bounded ansatz search does not
provide it. This may be expensive even though it avoids reconstructing P.

For knots, fixed-color fusion matrices grow with color and cannot simply be
passed as a fixed-dimension state system in n. The missing adapter theorem is
quantitative definite-summation/direct-image closure, including the inverse
Habiro transform. Garoufalidis–Lê §5.2 explicitly points to a priori initial-data
bounds from a proper q-hypergeometric summand (Yen for single sums, an extension
for multisums). Extracting and proving the explicit multisum bound remains
work; citing qualitative closure alone does not implement N.

Primary references:
- Garoufalidis–Lê, The colored Jones function is q-holonomic, Theorem 2 and §§4–5:
  https://arxiv.org/abs/math/0309214
- Garoufalidis–Lê, A survey of q-holonomic functions, §§7–8:
  https://people.math.gatech.edu/~stavros/publications/survey.qholonomic.pdf

The earlier TG=UP backend remains an optional verifier for callers already
holding a proved P. It is not the required route for this bound-only algorithm.


### Lean J/C holonomicity milestone (2026-10-01, v1.34.0)

The full formal knot sources now have unconditional all-index recurrence
existence proofs: `JonesHolonomicity.jones_hasRecurrence` for the existing formal
Jones sequence and `CyclotomicHolonomicity.hasRecurrence` for the inverse Habiro
sequence. Their only knot inputs are P and IsPlatKnot P; all finite support,
source recipe and boundary obligations are discharged inside Lean. Full build:
9057 jobs; final axioms: propext, Classical.choice, Quot.sound.

These proofs do not certify a particular CRT-reconstructed operator. To derive
a computable finite cutoff for Ghat F, the remaining step is a quantitative
mixed-source recurrence construction or equivalent order/singularity envelope,
then exact finite-window propagation. Noncomputable existence alone supplies
no numerical cutoff or executable extraction. The local Hhat algebra producer
and reduction/minimality work above remain unfinished; this Lean milestone
changes neither their status nor the solver's v1.33.0 maturity.
