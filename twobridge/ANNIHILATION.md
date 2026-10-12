# Stored operator certification from finite geometric trace data

Run the four-knot regression with Sage:

```sh
sage -python twobridge/regress_stored_annihilation.py
```

Run one knot, or replay the exported certificate:

```sh
sage -python twobridge/automate_stored_annihilation.py --knot 5_1
sage -python twobridge/verify_stored_annihilation.py aj/data/stored_A_5_1_geometric_*.json
sage -python twobridge/test_annihilation_trace.py
```

This runs producers and independent replays and exports one aggregate receipt.
The automatic driver always uses symbolic CRT for a newly computed
multiplier, irrespective of system size. Saved witnesses/results are reused
idempotently and checked by the exact certificate stages. The lower-level
`certify_stored_annihilation.py` retains the original direct solver for
explicit diagnostics and checking supplied witnesses.

The certificate ends with `stored_A_in_Ann_J`. It binds the exact stored H
and A revisions and coefficient tables, geometric dependencies, parameter
conventions, source hashes, left multipliers, transport certificate, initial
residuals, and all-index coefficient regularity. These are exact Sage
certificates, not Lean proofs or claims of minimality.

## The argument implemented

Let q=t^-4, v=t^-2 and s=q^k. The geometric trace matrix is U(z), with
z=M^2+M^-2. It acts on the finite skein basis by columns. For inverse Newton
coefficient vectors c(k), the trace equation is

\[
 (\lambda(s)+\beta(s)E)c=\sum_{j=0}^m U_j^T Z^j c,
 \quad Z=a(s)+E^{-1},\quad E f(s)=f(qs)E,
\]

where a(s)=qs+(qs)^-1, lambda(s)=-(vs+(vs)^-1), and
beta(s)=-(qs-(qs)^-1)(vqs-(vqs)^-1). At negative indices c is zero.
Its initial vector comes from actual ambient bracket evaluations. In the
power basis it is (1,delta,...,delta^(r-1)), delta=-t^2-t^-2.

Use the equation at k+m to form the forward state
W(k)=(c(k),...,c(k+m)), of dimension r(m+1). No negative-index state
appears in its transition W(k+1)=T(q^k)W(k). The verifier expands the
original equation on independent free vectors to check this transition.

If e observes the first coordinate of c(k), put h=H e. Observation rows
shift by h -> sigma(h) T. Consequently h,Eh,...,E^n h are linearly dependent
for n=r(m+1). The exact dependence gives a nonzero R with R H e=0 for every
state, hence R H C=0 for the actual knot. Finite-field evaluations are used
only to certify independence of preceding polynomial rows. Dependence and
the final identity are checked over QQ(t,s).

This is a certificate for a residual recurrence, not cancellation of R.
If R has order d and its leading coefficient never vanishes for k>=0,
the d identities (H C)(0)=...=(H C)(d-1)=0 prove H C=0 by induction.
The implementation computes these initial values directly from the original
trace equation and its ambient initial vector. H and A are not used to
generate this prefix. Order-zero multipliers are handled by the same
nowhere-zero coefficient check.

The forward Habiro transform is

\[
 J(N)=\sum_{k=0}^{N-1}B_k(q^N) C(k),\qquad
 B_k(x)=\prod_{j=1}^k(x+x^{-1}-q^j-q^{-j}).
\]

`PoleUnboiler` constructs a rational adjoint weight r(s) and coefficients
for shifts of B_k(x). The pipeline independently checks the full rational
adjoint identity, records all lower endpoint terms, shifts the center so
every Jones color is positive, and homogenizes the forcing. To justify
the upper endpoint, sum first at generic x through T=center+positive.
The surviving upper indices begin at center+m+1, beyond the weight's poles
center,...,center+m-1. They therefore vanish at x=q^center. Cancellation of
interior terms precedes this specialization. This proves P J=0 for actual
J once the H certificate has passed.

Only then divide P by stored A in the Ore algebra. The database A acts on
F(n)=J(n+1); its coefficients are transported by Q=x/q. Verify P=R_J A_monic
exactly. The actual residual A_monic J satisfies R_J. Check its required
initial values using the actual trace prefix and the finite Habiro sum,
then propagate by the checked regular recurrence. The stored leading unit
is also checked, so the final claim concerns the actual database A.

## General input and current geometric coverage

The certificate engine has no knot-specific algebra. For other two-bridge
knots, supply the presentation and an independent braid fixing handedness:

```sh
sage -python twobridge/automate_stored_annihilation.py --knot 6_3 \
  --presentation 13 5 --braid 1 -2 1 -2 -2 1
```

This invokes symbolic relative fusion and independent slide reduction for U
alone. It does not use a full oriented longitude matrix. It can be expensive;
the existence of the finite-state algorithm is not a runtime guarantee.
It is not launched by the small-knot regression.

For an arbitrary knot with independently identified finite trace data, use
`--knot NAME --trace FILE.json`. The manifest has `knot`, `q: "t^-4"`,
`U_polynomial_in_z` (a square matrix of exact strings), and `initial` (an
exact vector). The mathematical identification with that knot's skein trace
is an explicit input assumption. The algebraic engine works without a
two-bridge presentation, but does not prove that every knot admits this
particular finite polynomial trace presentation. The built-in independent
replay refuses to upgrade external geometry to a knot theorem without its
own provenance verifier.

Certification fails rather than issuing a success certificate when a required
identity, initial zero, factorization, coefficient regularity or geometric
binding fails. The current implementation requires nowhere-zero leading
coefficients; a recurrence with exceptional indices needs a larger prefix
and a singularity-aware propagation extension.

## Persistence and replay

The existing append-only Store is used throughout. Source/input changes
produce new task identities. Every completed geometric kernel, trace vector,
normalized orbit row and scale, adjoint coefficient, and certificate stage
is preserved. Completed tasks reuse their immutable results. Interruption
does not erase completed work. The regression reuses the independently
verified 5_1 multiplier as a witness and checks it against the current trace;
running without `--witness` constructs the multiplier from orbit dependence.

The separate verifier reads exact coefficients, rebuilds geometric inputs,
recomputes the actual trace prefix without its producer's cached values,
reconstructs transport and Ore division, and checks initial residuals and
regularity. Producer success flags are not accepted as proof inputs.

## CRT reconstruction of a residual multiplier

The automatic route always solves dependence by modular kernels on the
saved orbit rows, including small systems:

```sh
sage -python twobridge/annihilation_orbit_crt.py worker PARENT_TASK ORDER 536870909
sage -python twobridge/annihilation_orbit_crt.py worker PARENT_TASK ORDER 536870879
sage -python twobridge/annihilation_orbit_crt.py reconstruct PRIME_TASK_1 PRIME_TASK_2
```

The current modular adapter detects the column gauge c_i=t^(2i)c'_i and
descends the saved rows to u=t^4. Every monomial must satisfy the detected
congruence. If the gauge does not apply, the modular solver keeps u=t
instead. Both u and s remain symbolic in either case. The direct QQ(t,s)
solver is an explicit diagnostic, not an automatic fallback.

Each prime computes a whole rational-function kernel and verifies every
coordinate in GF(p)(u,s). The last dependence coefficient is normalized
to 1. Polynomial numerator/denominator representatives are reduced, and
denominators have leading coefficient 1, before coefficient CRT and Wang
rational reconstruction. Bad rank images, duplicate primes, inconsistent
normalizations and vanished denominators are rejected. A mismatching
leading profile needs replacement primes. Other failed reconstructions
request more primes.

All modular images and every reconstruction prefix are immutable. A
candidate is accepted only after exact polynomial dependence in QQ(u,s)
and replay in the ORIGINAL QQ(t,s) coordinates. Thus no unknown-height
stabilization assumption is used to prove the identity. More primes can
be added until reconstruction succeeds; Wang's theorem explains bounded
uniqueness, while exact replay supplies the final acceptance criterion.
The exported witness can be passed to the main pipeline with `--witness`.
