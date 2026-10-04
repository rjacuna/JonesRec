# Direct forward identity for the stored 8_11 operator

This is a proved rearrangement and leading-coefficient argument, not yet a
proof of the remaining finite-sum identity. No Lean proof is claimed here.

Use the repository's stored indexing F(s)=J(s+1), q=v^(-2), v=A^2 and
(QF)(s)=q^s F(s). Write the unchanged operator as
Ahat=sum_{r=0}^{13} a_r(q,Q) E^r with coefficients on the left.
For n>=13 put s=n-13. Its action at s is

    a_13(q,q^s) F(n) + sum_{r=0}^{12} a_r(q,q^s) F(s+r).

Thus if a_13(q,q^s) is nonzero, vanishing is equivalent to

    F(n) = -sum_{r=0}^{12} a_r(q,q^(n-13)) F(n-13+r)
                    / a_13(q,q^(n-13)).

Every source index s>=0 arises as n-13. Proving this identity for all n>=13
therefore proves all-index annihilation. The first thirteen F-values are
inputs on the right, not an additional missing residual prefix. If writing
J by its dimension indexing instead, substitute F(t)=J(t+1) everywhere.

## Leading coefficient: complete informal proof

The raw integer coefficient table has 457100 terms, including 20853 terms of
E-order 13. Its top coefficient contains 8*q^638*Q^114. Every other term has
q-exponent strictly less than 638, and all terms have Q-exponent at most 114.
Negative exponents are allowed: these are Laurent polynomials.

For every integer s>=0, each other term c*q^e*Q^j specializes to exponent

    e+j*s < 638+114*s.

Consequently a_13(q,q^s) has the unique highest term
8*q^(638+114*s), and is nonzero in Z[q,q^-1] and Q(q). The finite inequalities
were checked against every original top-coefficient term by
aj/bench/certificate_811_forward_identity.py; leading_envelope.json pins the
raw operator hash. This is exact characteristic-zero arithmetic, without
Jones samples or finite-field specialization. It is not kernel formalized.

## Independent sequence formula and actual missing identity

ChannelNetwork811.jones_channel_source already proves the source S_v(s):

    v^(-2*s*(s+2))/[s+1]_v *
    sum_{k1,k2,k3=0}^s H(s,k1) H(s,k2) H(s,k3)
      Z_2(s,k1) Z_-1(s,k1,k2) Z_2(s,k2,k3) Z_-3(s,k3),

where H(s,k)=(-1)^k [s-k]!_v/([k]!_v^2 [s+k+1]!_v), and each Z is its
independently defined finite factorial sum. The CAS source expands those
four Z definitions as held sums, with their correct supported lower bounds.

The exact remaining claim is S_v(n)=the forward expression formed from
S_v(n-13),...,S_v(n-1), uniformly for natural n>=13. Rearrangement proves
neither this claim nor a simplification algorithm for its nested sums.
This claim is independent of defining a sequence by the proposed recurrence.

For the CAS source, the quantum factorial product identity is

    [t]!_v = v^(-t*(t-1)/2) (v^2;v^2)_t/(1-v^2)^t.

It follows directly from [j]_v=v^(1-j)*(1-v^(2*j))/(1-v^2) and multiplying
j=1,...,t. The source retains summation bounds and uses this product identity;
no Jones recurrence or missing source equation is supplied as an assumption.

No CAS reduction to zero or informal proof of the remaining sum identity
has been obtained at this checkpoint. Do not start Lean expansion of that
identity until a mathematical reduction or inspectable CAS derivation exists.

## Exact shift reduction and disjoint source domains

Define the seven-coordinate summand T_s(k1,k2,k3,j1,j2,j3,j4) from the above
factorial expression. Its supported domain D_s is

    0 <= ji <= s (i=1,...,4),
    0 <= k1 <= min(j1,j2),
    0 <= k2 <= min(j2,j3),
    0 <= k3 <= min(j3,j4).

Finite reordering of the original supported sums gives S_v(s)=sum_{D_s} T_s.
Every vertex factor depends only on the k's and j's. Therefore on D_s, for
r>=0, factorial product cancellation proves

    T_{s+r}(x) = T_s(x) R_r(v,s,k1,k2,k3),

    R_r = v^(-2*r*(2*s+r+2)) * [s+1]_v/[s+r+1]_v *
          product_{a=1}^3 product_{t=1}^r [s-ka+t]_v/[s+ka+1+t]_v.

Proof: [m+r]!_v/[m]!_v=product_{t=1}^r [m+t]_v by the factorial definition.
Apply it to the numerator and denominator of each H(s,ka); the [ka]! factors
cancel. Dividing the scalar normalizations gives the displayed power of v and
quantum-integer quotient. All factorial indices in this argument are
nonnegative on D_s, and all denominator quantum integers have positive index.
They are nonzero as rational functions of the indeterminate v.

D_s is a subset of D_{s+r}. Partition its complement by the first vertex label
ji exceeding s. The four resulting shells are disjoint: in shell i, earlier
labels are <=s, ji is in {s+1,...,s+r}, and later labels are <=s+r. The k bounds
remain the adjacent minima. Thus, with no omitted terms,

    S_v(s+r) = sum_{D_s} T_s R_r + sum_{i=1}^4 sum_{shell_i} T_{s+r}.

This proves an exact decomposition of the full residual into

    sum_{D_s} T_s * (sum_{r=0}^{13} a_r(v^-2,v^(-2s)) R_r)
       + sum_{r=1}^{13} a_r(v^-2,v^(-2s))
                           * sum_{i=1}^4 sum_{shell_i} T_{s+r}.

The rational R_r contains at most 3*r+1 nontrivial quantum-integer quotients
and one monomial. Writing N=v^s and Ka=v^ka makes it a rational expression in
five independent variables v,N,K1,K2,K3; it does not require finite-field
specialization. The file certificate_811_direct_shift_normalization.wl gives
this expression and each actual shell explicitly.

The statement that these interior and shell contributions cancel is still
unproved. The direct full Mathematica Activate/FullSimplify attempt timed out
at 180 seconds after assembling the exact target (3667314 expression leaves);
peak physical footprint was 2425129768 bytes with no swap growth. This is a
failed proof attempt, not evidence for or against the identity's truth.
