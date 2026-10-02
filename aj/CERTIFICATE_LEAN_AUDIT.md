# Certificate-to-Lean audit and implementation contract

Checkpoint: 2026-10-02. The search lanes are actual-source 8_11 and other
knots in increasing source complexity. Neither an algebraic certificate nor
a local component recurrence is a completed Jones annihilation theorem.

## Reviewed proof boundary

The actual 5_2 route starts with TwistedSource52.jones_channel_source,
derived from the braid source, not from a supplied scalar annihilator.
TwistedChannel's two channel recurrences and first-order boundary relation
come from summand identities and finite summation. Forward transitions divide
only under k<=n; backward transitions have globally regular denominators.
TwistedOuter proves the actual outer factorial ratios under their interior
restrictions. TwistedChannelTail.window_tail proves the short shifted tails
at every outer color, including zero. These are source laws, not a recurrence
assumed for the sequence being certified.

FiniteSumCertificate.annihilates connects a fixed PolyAction operator to an
arbitrary finite-dimensional lattice source. Its hypotheses are the exact
source equality, finite support of every shifted source and flux, and a local
divergence identity for the actual operator coefficients. It has no scalar
annihilation, holonomicity, residual-recurrence, or sampled-zero premise.
MovingBoundary.annihilates_of_certificate is the alternative when the
rational interior flux is only regular below the moving endpoint: every
shifted upper tail is included explicitly. Both interfaces are soundness
theorems for supplied proof data; neither manufactures that data.

All reviewed headline source and assembly declarations build using only
propext, Classical.choice and Quot.sound. This audit covers the listed route;
it does not certify every historical module in the repository. Existing
reference-recurrence examples and source-budget theorems have different
premises and must not be substituted for an actual fixed-Ahat certificate.

## Mathlib reuse and unnecessary assumptions

FiniteSummation already uses finsum_comp_equiv, finsum_sub_distrib,
finsum_sum_comm and support transport instead of a custom summation engine.
Its unnecessary Field requirement was reduced to Ring. Mathlib's
mul_finsum' uses the already supplied finite-support proof, so no field or
no-zero-divisor assumption is needed for that step. PolyAction currently
declares its operator type over fields; the new operator-facing theorem
retains that API requirement rather than changing unrelated operator code.

MovingBoundary uses Mathlib's sum_range_add, sum_comm and sum_range_sub.
TwistedChannelTail.factorial_shift no longer requires v!=0: its proof is a
direct product identity. An unused factorial-nonvanishing assertion was also
removed from outer_tail. Genericity remains where division or signed powers
really require it. No sampled values enter these proofs.

## Required artifact chain for any supported knot

1. Record the actual braid/plat, normalization, index convention, stored
   operator and file digest. Coefficient row (b,j,e) means c*q^e*Q^j*E^b,
   with QF(n)=q^nF(n); F(n)=J(n+1) in the current knot pilots.
2. Produce a source rewrite trace whose Lean proof identifies the search
   source with actual Jones. Merely replaying the Python compiler at several
   colors is an input check, not this proof. Reuse PlatGlobalSource and
   primitive recoupling/factorial laws rather than assuming the compiler.
3. Each source reduction must include its local operator/flux identity,
   gauge restoration, support restrictions, and both boundaries. A local
   relation must retain a documented path back to the fixed global target.
4. Export the fixed-Ahat divergence in the final state or raw multisummand.
   Lean checks rational identities after clearing denominators, and proves
   nonvanishing on each lattice region where division occurred. Clearing a
   denominator alone does not establish the uncleared identity at its zeros.
5. Check flux support or explicit boundary cells. Finite support of the
   source alone does not imply finite support of the rational flux. Poles at
   support creation must be handled by reciprocal-factorial identities or
   separate finite tail identities, not by evaluating a rational expression
   at the pole. Then invoke the generic assembly theorem.
6. The final declaration acts with the actual stored operator on actual
   Jones at all natural indices. It must have no remaining certificate,
   source-transition, boundary, scalar-annihilation or sequence-value premise.
   Audit its axioms and kernel build. Samples, modular probes and local
   certificates remain diagnostics until that declaration exists.

This chain is a generic checking interface, not a proof that every knot's
certificate search terminates. Unknown source-to-state conversions, failed
ansatz bounds and unresolved boundaries are reported as unfinished work.

## Proof performance

The current factored rational exporter still expands large polynomials in
its final ring check. All four A52ChannelProof checks were intentionally
terminated without acceptance; Proof0 exceeded29 CPU minutes and4GB RSS.
A52ChannelTop has passed. No interior check has yet been accepted. Six
exporter tests, including kernel acceptance and deliberate tampering
rejection, pass, but do not validate the knot files. No large check from
that run remains active.

The next scalable exporter should retain the elimination/rewrite DAG, cache
small polynomial identities and transport them through Polynomial/MvPolynomial
evaluation homomorphisms. Each stage must refer to the same actual operator
and source. Huge integer polynomial arithmetic can use the existing PackedNat
foundation through Recon.PolynomialCircuit and Recon.PackedModularCircuit.
Their signed/multivariate bridge and bounded modular soundness now pass the
kernel, including rejection tests for degree collisions, insufficient CRT
height and unchecked coefficient tails. They are not yet wired into the
actual knot exports. Replacing kernel checks with native_decide would change
trust and is outside the requested route.

Specializing q=g must not identify a formal Q with the periodic value g^n.
ModularIdentityCheck proves that g^(L*n)-1 vanishes for every n if p-1 divides
L, while the formal polynomial Q^L-1 is nonzero for positive L. Valid
specialized checks keep the other variables formal, use more distinct
q-points than a proved degree bound, and lift coefficients with a proved
height bound. A fixed list of such checks needs bounds for the represented
identity, not merely for the stored operator coefficients. The complete
variable-length Jones sum has not been encoded as a uniformly bounded
polynomial identity; the existing finite certificate identities have that
shape, but still need their source and boundary assembly.
