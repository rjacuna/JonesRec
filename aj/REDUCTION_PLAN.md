# Certified reduction to a minimal annihilator

## Correction governing the generic Ann certifier (2026-10-02)

This file describes conditional factor reduction under an explicit initial
AnnAll premise. It does not certify a CRT guess for a sequence given by its
knot presentation. That separate task must use the presentation-to-budget
bridge and candidate_annihilates_iff_windows, with cutoff
max(onset,B+1)+d (N=B+d+1 in the regular-onset case). No separately supplied
residual recurrence is a substitute for the missing quantitative source proof.
The standalone candidate exporter and Lean residual-recurrence certificate
wrappers described in older entries have been deleted. Those entries are
historical. Preserve this separation in implementations and progress reports.

## Whole-family discovery and L9 integration (2026-10-02)

The exact Sage solver now decides a supplied Q(q)-linear coefficient space,
without bounds on its unknown scalar parameters. It derives a common residual
recurrence from P by simultaneous Ore remainders, includes the full prefix,
and computes the entire parameter kernel. Exact right-gcds produce factor
proposals. The discovery CLI kernel-checks every accepted pointwise reduction
chain before reporting kernel_checked=true.

Fast discovery avoids the common recurrence when requested: fit a few windows,
extract exact gcds, then independently certify each retained factor. A fitted
kernel is not an all-index proof. Modular scouting reuses existing fast Habiro
transform and Hhat extension under the explicit initial-annihilation assumption.
For 8_9 at q=2 and 3 modulo 1073754191, order 9/Q-degree 44 has a one-dimensional
kernel on 591 windows. At q=2,Q-degree 40 has zero kernel. The q=2 factor matches
the previous modular factor up to scalar. These are discovery evidence only.

```sh
sage -python aj/factor_discovery.py aj/examples/reduction_planted.json \
  --E-order 1 --Q-degree 0 --fit-windows 1 --lean /tmp/FoundFactor.lean
sage -python aj/factor_scout.py 8_9 --E-order 9 --Q-degrees 40,44 \
  --terms 600 --output /tmp/HhatScout.json
```

OperatorSpacePacked lifts a packed modular inverse to injectivity of an actual
polynomial residual matrix over Q(q), with all matrix correspondence and
specialization obligations retained. factor_family_packed.py generates those
proofs for arbitrary supplied operator spaces, including Laurent row scaling.
It proves every nonzero parameter vector has a nonzero actual residual. It does
not merely verify an inverse detached from the sequence. Altered samples,
matrices and inverses are rejected by Lean. No global factor cover is claimed.

Remaining global work: symbolic lifting of the Hhat factor; complete degree/pole
and parameter-class coverage from the input operator; elimination/retention of
all classes; final all-index minimal-order certificate. The current bounded
rectangle is not that complete cover. No knot minimality theorem is claimed.

## Active factor-machine checkpoint (2026-10-01)

The current priority assumes the initial operator annihilates F at every index.
`factor_machine.py` now provides lazy exact right-factor testing, cached values,
strict-order recursive reduction, and mandatory kernel checking of the generated
pointwise chain and individual nonzero residual witnesses. General source
budget assembly is deferred while this priority is active.

`Ore/FactorReduction.lean` proves the finite decision for a supplied factor:
if P=T B and P F=0, a verified regularity threshold N0 for T and zero
residuals at every N<N0+ord(T) imply B F=0 for every index. A single
nonzero residual rejects pointwise annihilation. No residual annihilation
is assumed.

Run the planted complete *reduction certificate* path:

```
python3 aj/factor_machine.py aj/examples/reduction_planted.json \
  --monomial-search --lean /tmp/PointwiseReduction.lean
python3 aj/test_factor_machine_lean.py
```

This is not a complete minimality algorithm yet. Supplied candidates and the
optional bounded monomial family are discovery inputs, not global coverage.
`factor_coverage.py` checks bookkeeping only through an independently provided
mathematical backend; there is no default completeness oracle. Parameter
families, actual orbit-matrix provenance and L9 whole-class exclusion remain
open. The required Ann(F) semantics is pointwise at every index. One nonzero
residual rejects the given operator. PointwiseMinimal formalizes minimal
E-order; the final certificate uses that definition. Scalar-family prefix
repair is enabled by default; --no-prefix-repair restricts testing to supplied
representatives. Existing germ minimality is not the final claim.


Historical implementation checkpoint (2026-10-01), superseded by the
completed qualitative J/C proof in Lean v1.34.0: the new Holonomic foundations,
centered support/gauge lemmas, symbolic plat and inverse-source bridges,
determinant support bounds and existential-bounds window theorem are checked
in commit 6ad1a21. The full default Lean build passed with these imported.
This is not yet the Garoufalidis–Le holonomicity theorem: proper-multisum
existence, its nonzero specialization, the complete source compiler and
quantitative bounds from that compiler remain open. Work is now executing
on exact Habiro inverse factorial weights, finite-support summation, and
bounded Cramer relations with nonzero designated output coefficient.

Started 2026-10-01. This supersedes the earlier framing of native versus kernel
checking as the main product choice. The goal is to reduce an input annihilator
and certify minimality of the result, using L9 packed kernel arithmetic.

Current presentation work (2026-10-01): use generated 8_9 and 8_13 plat
sources, with 5_2 as an external-package benchmark. The lessons audit and
implementation status are in `ANN_CERT.md`, "Plat sources and lessons audit".
Do not expand the symbolic certificate search blindly: first measure modular
profiles, distinguish certificate poles from normalization denominators,
then reconstruct and verify promising identities. An order-three local
ansatz for 8_9 now has a line at two modular points; generic lifting and
boundary certification remain open. No new unconditional knot Ann or
minimality theorem has been claimed.

## Notation and contract

For every sequence F : Nat -> K, (Q F)(N) = q^N F(N) and
(E F)(N) = F(N+1), so E Q = q Q E. In particular (Q C)(k) = q^k C(k).
Use P = T B for a proposed reduction, reserving Q for multiplication.
B is the right factor and T the left cofactor. Testing T instead requires
its own residual recurrence; P F = 0 does not imply T F = 0.

Input is a nonzero P, exact values of F, and a proof or explicit hypothesis
P F = 0 pointwise from a KNOWN index. Output should be a monic minimal
operator M in the localized Ore ring, with a reduction chain and a minimality
certificate. Until the initial Jones/Habiro annihilation is proved, the final
theorem is conditional on it and the correctness of the supplied values.
Finite fitting, a modular kernel, or a factor at q=2 does not discharge that
hypothesis. Generic reduction requires identities over Q(q)(Q).

## Mathematical reduction

Verify P = T B; set H = B F. Then T H = 0. Beyond all poles and zeros of the
leading coefficient of T, d = ord T consecutive zero values of H propagate
forwards. For polynomial coefficients these use at most ord P consecutive
F values. A tail result gives a germ annihilator; check the finite prefix
separately to get pointwise annihilation. Unknown eventual validity is not
enough to justify a particular sample window.

For an integer Laurent polynomial a(q,Q), let D be its q-exponent span.
At N>D the intervals of exponents contributed by different Q powers in
 a(q,q^N) are disjoint, so a nonzero a cannot vanish. A single Q-power
never vanishes at symbolic q. This conservative singularity bound can later
be sharpened by checking the finitely many exceptional indices. It does not
apply verbatim after numerical specialisation of q.

For an arbitrary trial B, verify T B = U P, T nonzero (a common left
multiple supplies this). Then use the same residual theorem. This is also
how to test a left cofactor independently.

## Implemented

- `lean/JonesRec/Ore/ZeroWindow.lean`: zero_tail_of_window,
  germ_eq_zero_of_window, zero_of_window_and_prefix. The recurrence and
  nonzero-leading-coefficient hypotheses are explicit, including d=0.
- `aj/reduce_window.py`: exact sparse Ore multiplication, factor identity
  check, symbolic integer Laurent residuals, conservative leading singularity
  threshold and required-value indices. Returns conditional_zero_tail or
  window_failed; reports whether the factor is a proper reduction. `--lean`
  exports pointwise zero-tail and germ-annihilation theorems, conditional only
  on the input recurrence and supplied exact values. Lean independently checks
  the expanded product action, leading regularity and residual window.
- `Ore/SingularWindow.lean`: injectivity of (e,j) -> e+N*j for e<N;
  nonvanishing of a sparse polynomial and its image in Q(q). The exporter
  handles Laurent powers by a nonzero q-power factor, and handles a single
  Q-power without imposing an unnecessary lower bound on N.
- `Ore/PolyAction.lean`: polynomial-coefficient operator lists, twisted
  multiplication and pointwise action, with a proved composition law; an
  embedding whose action agrees with the existing localized Ore ring on
  germs; factor-window reduction and the arbitrary-candidate T B = U P rule.
  This layer has no rational-in-Q poles; clear those denominators before use.
- `lean/gen/reduction/pilots.py` regenerates eight kernel-checked examples:
  planted, delayed singularity, Laurent coefficients, a single Q-power with
  a nonconstant q coefficient, order zero, a two-step chain, a denominator-cleared nonmonic factor, and an already-minimal input. `Check/Reduction/Minimal.lean`
  proves the planted output E-q generates Ann(F), assuming the original
  recurrence (E-2)(E-q)F=0 and F(0)=1, F(1)=q.
- `aj/test_reduce_window_lean.py`: the kernel accepts the original certificate
  and rejects altered products, sequence values and leading witnesses.
- `aj/test_reduce_window.py`: noncommutative product orientation, planted
  factor, delayed singularity, bad identity, order zero and notation.
- Pretty-printer command-line surfaces show Q's action on J(N) or C(k).
  The default expressions already used Q. Explicit --convention x remains
  the storage-coordinate diagnostic; Ahat needs its existing index shift.

- `aj/reduce_search.py`: bounded discovery of E-c*q^a*Q^j factors, exact
  monic right division, and recursive reduction with the pointwise threshold
  propagated through every step. `--lean --check-lean` checks the composed
  proof. For a final monic first-order monomial factor with a nonzero window
  value, it also proves that the factor generates Ann(F). Search exhaustion
  alone remains `not_certified`.
- `aj/reduce_sage.py`: exact right division over Q(q,Q) for supplied nonmonic
  candidates. Clears denominators to T B = D P before independent checking.
  This is a division backend, not a complete generic factor finder.
- `Ore/PackedNat.lean`: carry-bounded packed convolution and dot products,
  modular matrix products, and inverse certificates proving nonsingularity.
  Rows/columns are packed once; matrix arithmetic checks use `decide +kernel`,
  with primality established by proof-producing `norm_num`.
  `lean/gen/packed/pilot.py` generates synthetic or supplied matrix pilots.
  Connecting packed products throughout orbit-witness construction remains.

A failed zero window
is not by itself a certificate of nonzero germ (that requires the trailing
coefficient conditions in Seq.germ_ne_zero_of_window).

## Next milestones, in dependency order

1. **Done for polynomial-in-Q operators with integer Laurent-q coefficients:**
   symbolic singularity bound, pointwise composition and conditional Lean
   export. Extend normalization/export to general rational coefficients as needed.
2. Extend the implemented bounded monomial discovery and supplied-candidate
   division to general factor reconstruction; verify factors generically,
   request the precise additional honest values needed by the window, and
   recurse only on a certified annihilating factor. Strict order descent
   guarantees termination of accepted reductions, not completeness of search.
3. Support arbitrary candidates via T B = U P. Handle higher-dimensional
   class solution spaces explicitly; one-dimensional modular kernels alone
   are not a complete factor algorithm.
4. Pilot on planted products, then the suspected reducible Habiro operators
   of 8_9, 8_13 and 8_6. Never promote specialised evidence to a generic result.
5. Certify final minimality via complete admissible-order/class coverage,
   exclusions and resolved classes. Exhausted search is not a certificate.
6. L9: carry bounds and packed matrix/inverse proofs are implemented.
   Benchmark and connect them to the existing 8_11 orbit-witness construction
   and resolved-class checks. Search stays untrusted; final checking is kernel-only.

Result states: certified minimal; certified reduction with outstanding
obligations; or unverified candidate. Expose the original annihilation
hypothesis in every conditional result.

Background: Garoufalidis–Le, A survey of q-holonomic functions (2016),
https://people.mpim-bonn.mpg.de/stavros/publications/survey.qholonomic.pdf.
The forward-window theorem here is elementary recurrence induction.

## Running the first complete certificate path

```
python3 aj/reduce_window.py aj/examples/reduction_planted.json --lean /tmp/Reduction.lean
cd lean
lake build JonesRec.Ore.PolyAction JonesRec.Ore.SingularWindow
lake env lean /tmp/Reduction.lean
lake build JonesRec.Ore.Check.Reduction.Minimal
```

JSON operators are rows [E-order, Q-degree, q-exponent, integer coefficient],
all in the displayed sequence's own Q coordinate. Values map index strings
onto lists [q-exponent, integer coefficient]. `valid_from` is the explicit
start of the assumed input recurrence. Missing values and failed identities
are rejected. A failed residual window is reported but never exported as a
zero-tail theorem. `proper_reduction=false` identifies the order-zero-cofactor
case; its theorem is valid but it does not decrease order.

Certificates expose `zero_tail` as well as `annihilates` so the next reduction
can use the newly proved pointwise threshold. This avoids introducing a fresh
annihilation assumption at each stage. Bounded discovery and recursive proof composition now work on planted data.
General reconstruction, recursive runs on knot data, resolved classes and
full L9 witness integration remain outstanding. No Habiro order drop has been certified by this milestone.


## Discovery and recursive certificates

```
python3 aj/reduce_search.py aj/examples/reduction_planted.json \
  --lean /tmp/ReductionChain.lean --check-lean
sage -python aj/reduce_search.py input.json --candidates factors.json \
  --rational-division --lean /tmp/ReductionChain.lean --check-lean
python3 aj/test_reduce_search.py
sage -python aj/test_reduce_sage.py
python3 aj/test_packed_lean.py
```

The planted example automatically rejects E-2 using the sequence window,
retains E-q, and returns `minimality=kernel_checked_conditional`. The chain
pilot reduces order 3 to 2 to 1 while retaining threshold 4, then proves
minimality under the original recurrence and supplied-value hypotheses.
These theorems concern germs (eventual sequences); all-index annihilation
still requires checking the finite prefix.


`Sys/WitnessPacked.lean` connects a packed inverse certificate to `witnessM`.
Its explicit `hA` obligation identifies the supplied residue matrix with
`witnessML`; that computation is not bypassed. The bridge compiles with only
standard axioms. `lean/gen/packed/from_mincert.py` reconstructs actual corpus
matrices for inverse-check benchmarks; its output alone does not certify
this orbit-matrix identity or complete a class exclusion.

A synthetic 66x66 inverse over F_65537 kernel-checks in 21.99 seconds on this
machine (one run, including startup, under concurrent load). The initial
naive primality check was interrupted; the completed run uses `norm_num` for
primality. The 12x12 F_89 pilot took 2.88 seconds. No speedup ratio is claimed.
`aj/test_packed_lean.py` accepts a valid inverse and rejects both an altered
inverse and an altered packed row.


The actual 8_11/q=2 order-3 class-0 inverse (k=2, d=44, matrix size 66,
p=1082415077, x0=934295572) kernel-checks in 17.84 seconds, with only
`propext`, `Classical.choice`, and `Quot.sound` in the axiom audit. This is
an inverse-only benchmark, not a completed orbit-witness or minimality proof.
Reproduce from the existing local corpus:

```
sage -python lean/gen/packed/from_mincert.py out/mincert/8_11_g2_system.json \
  --order 3 --output /tmp/packed811.json --lean /tmp/Packed811.lean
cd lean
lake env lean /tmp/Packed811.lean
```

## First-operator certification from the knot presentation (2026-10-01 correction)

The implemented window theorem is NOT yet a certificate that the initial
CRT-reconstructed Hhat or Ahat annihilates its sequence. It assumes a proved
residual recurrence. The missing task is to derive that recurrence, or a
sufficient bound for one, from the braid/plat presentation independently of
the guessed operator. CRT uniqueness in a chosen box is not this proof.

Literature: Garoufalidis–Le, *The colored Jones function is q-holonomic*,
Theorem 2 and Sections 3–5, gives effective presentation-based recurrence and
initial-condition bounds for J, and a constructive q-holonomic expression
for the cyclotomic sequence. Section 5.2 uses the same leading-coefficient
q-span argument as SingularWindow. These are theoretical bounds; this repo
has not extracted a numerical presentation-based bound or formalised the
state-sum-to-recurrence construction.
https://people.mpim-bonn.mpg.de/stavros/publications/holonomic.pdf

The precise decision problem depends on the input representation:

* Samples plus the promise of q-holonomicity do not suffice for a terminating
  general identity decision. A delayed step F_T(N)=0 for N<T and 1 otherwise
  is q-holonomic: (Q-q^(T-1))(E-1)F_T=0 for T>=1. It agrees with zero on an
  arbitrarily long initial segment but is a nonzero germ. Even a total
  evaluation program with this promise is insufficient: return 1 exactly
  when a specified Turing machine has halted within N steps. Every such
  sequence is zero or a delayed step, so deciding 1 in Ann(F) would decide
  nonhalting. This is an elementary reduction, not a claim that a structured
  holonomic representation has an undecidable zero test.
* An effective proper-q-hypergeometric state sum from a knot presentation
  carries additional structure. Apply closure/elimination to the residual
  H=Ghat F, including summation boundaries and normalisation. This supplies
  a nonzero homogeneous residual recurrence R H=0 and its valid starting
  index. It need not compute the minimal recurrence or assume Ghat F=0.

Concrete sufficient count once that construction is certified: let r=ord R,
D=span_q(lc R) after Laurent normalisation and denominator clearing, and let
n_* be the known pointwise starting index. Set N0=max(n_*,D+1). If H vanishes
for 0 <= N < N0+r, then it vanishes identically (prefix plus r-term tail
window). For s=ord Ghat this uses F(0),...,F(N0+r+s-1), i.e. N0+r+s values.
The tail-only test uses r windows starting at N0. Rational-in-Q coefficients
require handling poles; use polynomial representatives for all-index claims.
This count is deliberately conservative and avoids endpoint ambiguity.

A presentation-only count cannot certify arbitrary unbounded candidate
operators: already for the unknot F=1, the nonzero multiplication operator
prod_{j=0}^{M-1}(Q-q^j) kills the first M windows but does not annihilate F.
Use B(presentation,Ghat), or a bound uniform over a FIXED candidate support.

Uniform fixed-support construction (our deduction from effective closure):
for each (b,j) in a finite support S, construct an annihilator of
u_bj(N)=q^(j*N) F(N+b). A common left multiple R_S annihilates all these
sequences, hence every sum c_bj(q) u_bj with c_bj(q) in Q(q). The window bound
from R_S is therefore valid for every reconstructed operator in S, independent
of its q-coefficient heights. This supplies the intended stopping rule for a
fixed reconstruction box. It is a mathematical construction, not yet an
implemented/formalised presentation-to-bound algorithm.

Next implementation priority: a certified state-sum/holonomic representation
from the existing braid/plat evaluator, a boundary-aware residual annihilator
(or degree/order bounds), and a Lean bridge to ZeroWindow. Keep the initial
annihilation hypothesis visible until this component is completed.


**Habiro probes rerun (2026-10-01):** at q=2, p=1073754191, all three
right divisions have zero remainder: 8_9 order 11 -> 9 (51/51 zero honest
windows), 8_13 order 14 -> 11 (19/19), and 8_6 order 14 -> 10 (20/20).
Witness kernels have dimension one. The random-operator controls fail every
window. Factors are now saved in `out/reduction_hhat/probe_*_g2.json`;
`lean/gen/reduction/hhat_probe.py` reproduces the tests. This is a replay of
the modular discovery stage, not a generic reduction certificate from the
new driver. Exact generic lifting, initial-annihilation certification and
minimality certificates remain outstanding. An overstrong consequence in
`out/casmin/C.md` was corrected accordingly.

## Constructive certifier implementation

The state-system backend and arbitrary-candidate residual construction are
now implemented; see [ANN_CERT.md](ANN_CERT.md). Complete generated proofs
start from state definitions and retain no scalar-recurrence assumptions.
The finite-sum telescoping interface is proved, including boundary conditions.
The still-missing component for Hhat/Ahat is generating and verifying that
constructive representation from the actual knot presentation.


### Telescoping milestone and remaining source bridge

The bounded univariate producer is implemented in `aj/telescoping.py`.
Figure-eight: order-2 inhomogeneous telescope -> order-3 homogeneous operator,
exactly matching the stored reconstructed Ahat after the color-index shift.
Lean checks the rational identity; the finite-sum theorem now explicitly
retains endpoint contributions. The implementation does not yet establish
the total term identities, finite support, or all-color identification with the
braid invariant. Complete these before claiming initial annihilation; then
generalize the producer to the braid/plat multisum and inverse Habiro transform.
See `aj/ANN_CERT.md` for the reproducible pilot and exact trust boundary.


### H-source progress and generic contract (2026-10-01)

Keep all residual/operator/certificate machinery independent of knot names and
of an order-one hypergeometric assumption on the sequence. Given a knot word,
the adapter must construct its holonomic description; Garoufalidis–Lê supply
the effective mathematical route. Formal inverse Habiro support and a plat
source bridge now exist. One exact local order-3 telescope for the generated
8_9 H-source is saved and verified algebraically; it is not Hhat itself.
Concrete local boundary discharge, remaining eliminations and the compiler's
all-index source identification are still required. The generic state route
now additionally proves the finite prefix when claiming pointwise Ann
membership. See ANN_CERT.md for replay commands and proof status.


### Requested formalization order: J/C holonomicity, then sufficient windows

Planning review (2026-10-01); none of the following new headline theorems is
claimed proved. Three agent reviews cover source semantics/architecture,
primary-source quantitative bounds, and the existing support/center proofs.

1. Build checked multivariate action and proper-term syntax over symbolic A:
   affine factorial/Pochhammer indices, quadratic phases, signs and explicit
   lattice support. Prove shifts with zero-extension conventions, products,
   diagonals and substitutions. Transfer to q=A^-4 only after parity and
   exponent divisibility are established.
2. Prove proper-multisum holonomicity, following Garoufalidis–Le/Wilf–Zeilberger:
   finite coefficient-space existence with NONZERO output projection, retaining
   inhomogeneous boundary terms and eliminating them recursively. A proof of
   existence is required; a successful bounded search on examples is not it.
3. Connect that checked syntax to the EXISTING formal plat source for arbitrary
   plat size/word. Reuse the proved Racah recurrences/endpoints and genericity
   facts. Derive isQHolonomic_jonesPolyP. Identify the inverse Habiro product
   weights with the appropriate proper-term formula and derive
   isQHolonomic_habiroFromPlat, with normalization/index conventions proved.
4. Formalize bounded-minor dependence and the support-only state bound reviewed
   in ANN_CERT.md. Prove N=max(onset,B+1)+d, including the full exceptional prefix.
   The executable computes no scalar annihilator; one is existential in the
   correctness proof. This first quantitative theorem is for fixed-dimensional
   state presentations, NOT the color-dependent fusion matrices.
5. Quantify the proper-multisum proof's finite spaces and boundary recursion to
   compute d,B,onset from the source presentation. Apply it to the residual
   expression G F, retaining dependence on G's E-order, Q-degree and q-support.
6. Reuse exact Laurent reconstruction for the finite checks. Instantiate first
   on 8_9 Hhat and factors, and measure whether the sufficient bound is usable.

Existing support/center reuse:
- Recon.Le.jonesPolyP_supportedIn_le and its Markov/3-braid predecessors give
  the A-support center c(n)=n(sA-sB)-wr*(n^2+2n) and halfwidth
  |word|*n^2+n*(sA+sB-2).
- WindowP.jonesQP_supportedIn_le converts the band under its knot/parity
  hypotheses. Translate n versus color N explicitly before application.
- For G=sum g_j E^j, propagate the band's shifts and coefficient supports to
  a rigorous residual-value band. Use the existing coefficient-height/CRT
  theorems for exact residual evaluations.
- A quadratic monomial gauge using the center can normalize the source phase
  and candidate operator; prove the shift-ratio transformation and nonzero
  gauge before using it in the dimension argument. Compute bounds both before
  and after centering: source complexity may shrink while G support increases,
  so an improvement is not automatic.
- LeBand's intermediate Good/UpTo/DownTo bounds may help bound the finite
  source-identity matrices. This requires a new bridge: final Laurent support
  alone does not bound order or leading-coefficient singularities (delayed
  step sequences already have support in [0,0]).

Literature gate: do not promote the inhomogeneous k-free order bound to a
homogeneous order bound without the boundary recursion. Garoufalidis–Le §5.2
points to Yen single-sum bounds and asserts a multisum extension; extracting
an explicit, hypothesis-correct quantitative theorem remains part of step 5.
The same checked source must feed qualitative existence, quantitative bounds
and finite evaluation, avoiding a gap between Python syntax and Lean semantics.

The literature review visually checked the displayed formula in
Garoufalidis–Le Theorem 5 (printed p.1268): J*=(4*S*T*b^2)^r/r!, with r
summation variables, S/T numerator/denominator Pochhammer factor counts, and
b the theorem's bound on affine-index and quadratic-phase coefficients.
The factorial is a DENOMINATOR. Keep the paper's precise hypotheses; this is
an order bound for a k-free relation and an inhomogeneous summed recurrence.
A homogeneous order and leading-coefficient support bound still require the
boundary/composition construction. §5.2 cites Yen for single-sum singularity
bounds and describes a multisum extension without supplying an executable
universal formula in that paragraph.

The quadratic gauge is explicit: if F(n)=q^{c(n)}F0(n), with
c(n)=alpha*n^2+beta*n+gamma integral in the chosen base variable, the jth
coefficient of the transported G acquires Q^(2*alpha*j)*q^(alpha*j^2+beta*j).
For the existing center theorem, initially use A rather than assuming division
of its exponent by four gives an integer. Both gauges preserve zero residuals
when their nonzero monomial factor is proved; choose the smaller of two
independently justified sufficient bounds.
