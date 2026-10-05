# Manual verification of the stored 8_11 annihilator

Started 2026-10-05. This is the persistent derivation record, intended to
support the eventual Lean proof. Stable labels below distinguish elementary
identities from the operator-specific cancellation that is still open.
No recurrence for the Jones sequence is assumed in this derivation.
No new Lean proof, finite-field experiment, or Jones-color verification is
being run. Existing correctness of the Jones source is used.

**Current conclusion:** the forward rearrangement, its nonzero denominator,
the source-domain reductions, and the local channel identities below are
established. They do not yet prove the stored annihilator. The new reduction
in M14–M22 expresses its residual using sixteen channel states and explicit
short boundary sums. Cancellation of that residual remains the obligation.
M23–M28 recover concrete lower-face evaluations and canonical finite
corrections from the existing Lean proof, with their hand derivations.

## M1. Indexing, scalars, and the exact operator

Work over the characteristic-zero rational-function field Q(v), with v an
indeterminate, q=v^(-2), and v=A^2. Quantum integers are denoted [h]=[h]_v.
Use the stored indexing F(s)=J(s+1), s in Nat. Operators act by

    (QF)(s)=q^s F(s),       (EF)(s)=F(s+1).

Thus EQ=qQE. Write the immutable operator with coefficients on the left:

    Ahat = sum_{r=0}^{13} a_r(q,Q) E^r.

Its input is `out/qholo/8_11_ahat.json`, with SHA256
`519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41`.
There are 457100 Laurent monomials. This derivation uses that operator, not a
new operator defined to match the sequence. Write

    a_r(s) := a_r(v^(-2),v^(-2s)).

N=v^s and K_a=v^{k_a} may be used as auxiliary commuting scalar variables.
They are not the Q operator; in these coordinates its evaluated value is N^-2.

## M2. Forward identity and why its domain is sufficient

At s=n-13, n>=13, the operator action is

    (Ahat F)(s)=a_13(s) F(n)+sum_{r=0}^{12} a_r(s) F(s+r).

Provided a_13(s) is nonzero, ordinary field algebra gives the equivalence

    (Ahat F)(n-13)=0
      iff F(n)=-sum_{r=0}^{12} a_r(n-13)F(n-13+r)/a_13(n-13).

Every natural action index s occurs as n-13. Therefore proving the right-hand
identity for every n>=13 proves all-index annihilation. The first thirteen
values on its right are inputs, not a missing prefix of residual equations.
For dimension-indexed J replace every F(t) by J(t+1).

## M3. Leading coefficient is nonzero at every natural index

The E^13 coefficient contains 20853 terms. Its distinguished term is
8*q^638*Q^114. Every other monomial c*q^e*Q^j satisfies e<638; every term has
j<=114. Negative e and j are allowed. For s>=0,

    e+j*s < 638+114*s.

Hence specialization has the unique highest Laurent term
8*q^(638+114*s), and a_13(q,q^s) is nonzero. This follows from independence of
Laurent monomials in characteristic zero, without sequence samples.
`aj/bench/certificate_811_forward_identity.py` checked these inequalities
against the raw table; `out/qholo/811_direct_symbolic/leading_envelope.json`
records the input hash and result. This finite check has not yet been replayed
in the kernel. The mathematical argument is complete given the recorded table.

## M4. Quantum factorial identities and support

Define delta=v-v^-1 and

    [h]=(v^h-v^-h)/delta,
    [m]!=product_{t=1}^m [t]                 (m>=0),
    rf(h)=1/[h]! if h>=0, and 0 if h<0     (h an integer).

v, delta, and [h] for positive integer h are nonzero in Q(v).
[0]=0 and [-h]=-[h]. Factorial multiplication gives

    [m+1]!=[m+1][m]!,
    [m+r]!/[m]!=product_{t=1}^r [m+t]       (m,r>=0).

The zero extension obeys the GLOBAL identity

    rf(h-1)=[h] rf(h).

Proof: for h>0 use the factorial equation; at h=0 both sides are zero;
for h<0 both reciprocal-factorial terms are zero. Do not divide this identity
by [h] at h=0. This is what permits support-edge telescoping below.

For m>=0, [t]=v^(1-t)(1-v^(2t))/(1-v^2), and multiplication yields

    [m]!=v^(-m(m-1)/2)*(v^2;v^2)_m/(1-v^2)^m.

Equivalently,

    [m]!=v^(m(m-1)/2)*(v^-2;v^-2)_m/(1-v^-2)^m.

These conversions justify the q-Pochhammer representation used by the CAS.
They introduce no recurrence assumption and apply only to nonnegative
factorial arguments, or with the rf zero extension stated separately.

## M5. Independently established Jones source

`lean/JonesRec/Holonomic/ChannelNetwork811.lean`, theorem
`jones_channel_source`, supplies the source from the actual braid presentation.
Write it as S(s), equal to F(s) after the repository's variable normalization:

    S(s)=c_s sum_{k1,k2,k3=0}^s H(s,k1)H(s,k2)H(s,k3)
            Z_2(s,k1) Z_-1(s,k1,k2) Z_2(s,k2,k3) Z_-3(s,k3),
    c_s=v^(-2s(s+2))/[s+1],
    H(s,k)=(-1)^k [s-k]!/([k]!^2 [s+k+1]!).

For an incident-label list I=(k) or (k,l), define

    w_alpha(j)=(-1)^(alpha*j) v^(alpha*j*(j+1)),
    t_alpha(I,j)=w_alpha(j)[2j+1] product_{h in I}([j+h]! rf(j-h)),
    Z_alpha(s,I)=sum_{j=0}^s t_alpha(I,j).

The source uses the four ordered channels

    I_1=(k1), alpha_1=2;
    I_2=(k1,k2), alpha_2=-1;
    I_3=(k2,k3), alpha_3=2;
    I_4=(k3), alpha_4=-3.

Since t is zero for j<max(I), summing j from max(I) to s is equivalent.
All factorial numerators have nonnegative arguments. In particular the
signed powers for alpha=-1 and -3 are (-1)^j, whereas alpha=2 has sign +1.

## M6. Reorder the seven-variable finite source

Expand the product of four finite channel sums and reorder the finite sums.
Let T_s(k1,k2,k3,j1,j2,j3,j4) be c_s times the three H factors times the
four t factors. Its supported domain is

    D_s: 0<=ji<=s for i=1,...,4;
         0<=k1<=min(j1,j2);
         0<=k2<=min(j2,j3);
         0<=k3<=min(j3,j4).

Then S(s)=sum_{D_s} T_s. This is finite distributivity and exchange of finite
sums, followed by removing terms with rf of a negative index. It is not an
analytic interchange of infinite sums.

## M7. Normalize a color shift on the common domain

For r>=0 and a point in D_s, all four vertex summands are independent of s.
M4 gives

    H(s+r,k)/H(s,k)=product_{t=1}^r [s-k+t]/[s+k+1+t],
    c_{s+r}/c_s=v^(-2r(2s+r+2))*[s+1]/[s+r+1].

The exponent uses
(s+r)(s+r+2)-s(s+2)=r(2s+r+2). Therefore

    T_{s+r}=T_s R_r,
    R_r=v^(-2r(2s+r+2))*[s+1]/[s+r+1]
         *product_{a=1}^3 product_{t=1}^r [s-ka+t]/[s+ka+1+t].

Every denominator index is positive on this domain; H(s,k) is nonzero for
0<=k<=s, so all divisions made here are legitimate. R_0=1.

In the commuting variables N,K1,K2,K3 this becomes

    R_r=v^(-2r(r+2)) N^-4r
      *(vN-(vN)^-1)/(v^(r+1)N-(v^(r+1)N)^-1)
      *product_{a,t}
          (v^t N/Ka-Ka/(v^t N))
          /(v^(t+1)N Ka-(v^(t+1)N Ka)^-1).

The elementary product composition is

    R_r(v,N,K)=R_{r-1}(v,N,K)*R_1(v,v^(r-1)N,K).

All thirteen needed instances were checked exactly as rational identities in
`out/qholo/811_direct_symbolic/check_shift_products.wl`, before the current
unbounded job; `shift_products.log` records the checks.

## M8. Seven-variable domain boundary, with no dropped terms

D_s is a subset of D_{s+r}. Partition its complement by the first ji>s.
Shell i has earlier j labels <=s, ji in s+1,...,s+r, and later labels <=s+r;
the adjacent-minimum bounds for k are unchanged. These four shells are
disjoint and exhaustive. Consequently

    S(s+r)=sum_{D_s} T_s R_r + sum_{i=1}^4 sum_{shell_i} T_{s+r}.

Substitution gives the exact residual

    sum_{D_s} T_s * sum_{r=0}^{13} a_r(s) R_r
      +sum_{r=1}^{13} a_r(s) sum_{i=1}^4 sum_{shell_i} T_{s+r}.

The current Mathematica job is simplifying this exact expression, using the
coefficient factorizations checked by expansion against the raw operator.
There is no assertion here that either contribution vanishes separately.

## M9. Local weight and factorial shifts

For each channel, w(j+1)=h(v^j) w(j), where

    one-index alpha=2:  h(D)=v^4 D^4;
    one-index alpha=-3: h(D)=-v^-6 D^-6;
    two-index alpha=2:  h(D)=v^4 D^4;
    two-index alpha=-1: h(D)=-v^-2 D^-2.

Proof: (j+1)(j+2)-j(j+1)=2j+2; the sign quotient is (-1)^alpha.
The label shift holds globally, including zero-support terms:

    t(k+1,j)=[j+k+1][j-k] t(k,j),
    t(k+1,l,j)=[j+k+1][j-k] t(k,l,j).

Use [j+k+1]!=[j+k+1][j+k]! and rf(j-k-1)=[j-k]rf(j-k).
The second-label version is obtained by exchanging k and l.

## M10. First-order local telescopes with their ACTUAL flux

Set V=v^k, W=v^l, D=v^j. In the following table, b0,b1 refer to a shift of
the first incident label; c(V,W,D) is a scalar, not the source normalization.

| Channel | b0 | b1 | c |
| --- | --- | --- | --- |
| one, alpha=2 | v(v^2 V^2-1) | (v^2-1)^2 | V^-1(D^-1-D^-3) |
| one, alpha=-3 | v | V^2(v^2-1)^2 | -v^4 V^3 D^3 |
| two, alpha=2 | v(v^2 V^2 W^2-1) | W^2(v^2-1)^2 | (W/V)D^-2 delta |
| two, alpha=-1 | v(v^2 V^2-1)(v^2 V^2 W^2-1) | V^2(v^2-1)^2 | -v^4 V^3 W(D^2-1)delta |

For one incident label define

    G(k,j)=w(j)[j+k]! rf(j-k-1)c(v^k,v^j).

For two labels define

    G(k,l,j)=w(j)[j+k]![j+l]!rf(j-k-1)rf(j-l-1)c(v^k,v^l,v^j).

The rational scalar identities to use are

    [2j+1](b0+b1[j+k+1][j-k])
      =h(D)[j+k+1]c(V,vD)-[j-k]c(V,D)                    (one),

    [2j+1](b0+b1[j+k+1][j-k])
      =h(D)[j+k+1][j+l+1]c(V,W,vD)
        -[j-k][j-l]c(V,W,D)                              (two).

These involve only Laurent rational functions, not channel sums. They are
already proved independently as `first_scalar` in
`lean/JonesRec/QSeries/TwistedChannel.lean` and
`lean/JonesRec/QSeries/TwoIndexChannelFirst.lean`. The hand expansion of the
first case is given next; all four can be checked by substituting quantum
integers and clearing powers of v,V,W,D and delta, without sequence values.

For one-index alpha=2, direct expansion gives

    [j+k+1][j-k]
      =(vD^2-vV^2-v^-1 V^-2+v^-1 D^-2)/delta^2,
    b0+b1[j+k+1][j-k]=v^3D^2+vD^-2-v-vV^-2.

After multiplying the scalar identity by delta, BOTH sides expand to

    v^4D^4 - v^2D^2 - v^2V^-2D^2
       + V^-2D^-2 + D^-2 - D^-4.

For the right side, use
h(D)c(V,vD)=V^-1(v^3D^3-vD) and
[j-k]c(V,D)*delta=V^-2(1-D^-2)-D^-2+D^-4.
This displays the cancellation, rather than assuming a local recurrence.

For the other three cases, multiplication by delta and Laurent expansion of
both sides gives these common expressions:

    one-index alpha=-3:
      -v^4 V^4 D^2 + v^4 V^2 D^4
      +v^2 V^4 D^-2 - V^2 D^-4;

    two-index alpha=2:
      v^4 W^2 D^4 - v^2 D^2 - v^2 V^-2 W^2 D^2
      -W^2 D^-4 + D^-2 + V^-2 W^2 D^-2;

    two-index alpha=-1:
      v^6 V^4 W^2 D^2 - v^4 V^4 W^2 D^-2
      -v^4 V^4 D^2 - v^4 V^2 W^2 D^2
      +v^4 V^2 D^4 - v^4 V^2 D^2
      +v^2 V^4 D^-2 + v^2 V^2 W^2 D^-2
      +v^2 V^2 D^-2 - V^2 D^-4.

To reproduce the expansion put

    p=vDV-v^-1 D^-1 V^-1,    m=D/V-V/D,
    p_l=vDW-v^-1 D^-1 W^-1, m_l=D/W-W/D,
    o=vD^2-v^-1 D^-2,       lambda=b1/delta^2.

The left side multiplied by delta is o*(b0+lambda*p*m).
For one label the right side is h(D)*p*c(V,vD)-m*c(V,D).
For two labels write c=delta*c0; the right side is
h(D)*p*p_l*c0(V,W,vD)-m*m_l*c0(V,W,D).
Use (v^2-1)^2=v^2*delta^2 to read lambda from the table.
A small integer-coefficient Laurent dictionary check on 2026-10-05 expanded
both sides of all four and found identical coefficients (6,4,6,10 monomials).
All expressions needed to reproduce this check are recorded here; no symbolic
summation or specialization was used.

Multiply the scalar identity by w(j)[j+k]!rf(j-k), with the extra
[j+l]!rf(j-l) in the two-label case. Use M9 and the GLOBAL rf identity in
M4 to get, for every natural k,l,j,

    b0 t(k,j)+b1 t(k+1,j)=G(k,j+1)-G(k,j)

and its two-label counterpart. No division by [j-k] or [j-l] occurs.
At j=0 at least one factor rf(-k-1) is zero, so G(...,0)=0. Sum the
pointwise identity for j=0,...,s; adjacent fluxes cancel exactly:

    b0 Z(s,k)+b1 Z(s,k+1)=G(k,s+1)

and analogously with l retained. The upper flux generally DOES NOT vanish.

## M11. Replace the flux by an upper summand, with safe denominators

The rf identity gives

    G(k,j)[2j+1]=t(k,j)[j-k]c(V,D),
    G(k,l,j)[2j+1]=t(k,l,j)[j-k][j-l]c(V,W,D).

Since 2j+1>0, division by [2j+1] is valid globally. Define

    eta_one(k,j)=[j-k]c(V,D)/[2j+1],
    eta_two(k,l,j)=[j-k][j-l]c(V,W,D)/[2j+1].

Then G=eta*t. Every b1 in M10 is a monomial times (v^2-1)^2, hence nonzero
for every natural label. Thus the exact global label chart is

    Z(s,k+1)=(-b0/b1) Z(s,k)+(eta(k,s+1)/b1) t(k,s+1).

There is an identical formula for two-label Z, and a second-label chart
obtained by exchanging k,l throughout, including the coefficients.
This keeps the boundary state; it does not replace it by zero.

## M12. Color shift and the support-creation exception

By the definition of the finite sum,

    Z(s+1,I)=Z(s,I)+t(I,s+1).

For j>=max(I), factorial cancellation and M9 give

    t(I,j+1)=u(I,j)t(I,j),
    u(I,j)=h(v^j)*[2j+3]/[2j+1]
                 *product_{k in I} [j+k+1]/[j+1-k].

All denominator indices are positive under that hypothesis.
The cleared equation

    t(I,j+1)[2j+1] product_{k in I}[j+1-k]
      =t(I,j)h(v^j)[2j+3] product_{k in I}[j+k+1]

holds globally by M4, but cannot be divided at j+1=k. Indeed t(k,k-1)=0
and t(k,k) is nonzero. Applying a divided recurrence there would delete a
new support term. The new reductions below only use u with j>=s+1 and
incident labels <=s, so they avoid this exception altogether.

## M13. Two-state matrices and correct shift order

For fixed incident labels set X(s,I)=(Z(s,I),t(I,s+1))^T. Its color shift is

    X(s+1,I)=C(s,I)X(s,I),
    C(s,I)=[[1,1],[0,u(I,s+1)]],            max(I)<=s+1.

Its first-label shift at a fixed s is

    X(s,k+1,l)=L(s,k,l) X(s,k,l),
    L=[[ -b0/b1, eta(k,l,s+1)/b1 ],
       [ 0, [s+k+2][s+1-k] ]].

For one label omit l; for the second two-index label exchange k and l.
The label chart is global (the lower diagonal entry may be zero); no inverse
of L is asserted. An r-step color transport is

    C(s+r-1,I) ... C(s+1,I) C(s,I),

with the rightmost factor acting first. For a simultaneous color and label
shift, coefficients of the subsequent matrix must be evaluated at the
shifted indices. They cannot be composed as constant commuting operators.

## M14. NEW: explicit short color transport without four inner sums

For each channel i and fixed labels with max(I_i)<=s, define

    P_{i,t}(s,k)=product_{h=0}^{t-1} u(I_i,s+1+h),
    P_{i,0}=1,
    B_{i,r}(s,k)=sum_{t=0}^{r-1} P_{i,t}(s,k),   B_{i,0}=0,
    z_i=Z_{alpha_i}(s,I_i),   tau_i=t_{alpha_i}(I_i,s+1).

Induction using M12 gives t(I_i,s+1+t)=P_{i,t}tau_i. Then finite addition,
without any annihilator assumption, gives

    Z_{alpha_i}(s+r,I_i)=z_i+B_{i,r}tau_i,
    t_{alpha_i}(I_i,s+r+1)=P_{i,r}tau_i.

Equivalently the exact r-step color matrix is

    [[1,B_{i,r}],[0,P_{i,r}]].

For our operator r<=13, B has at most thirteen terms. This transports the
actual source, not a guessed recurrence. Its divisions are safe on the
whole common k-cube because j=s+1+h>=s+1>max(I_i).

## M15. NEW: sixteen explicit channel states for the interior

Set W_s(k)=c_s H(s,k1)H(s,k2)H(s,k3). For a bit vector
epsilon in {0,1}^4 define the actual scalar source state

    X_epsilon(s,k)=product_{i=1}^4
                        (z_i if epsilon_i=0, tau_i if epsilon_i=1).

This notation is a product of four selected entries, not four new sequences
with assumed recurrences. Finite distributivity in M14 yields

    product_{i=1}^4 Z_i(s+r,I_i)
      =sum_{epsilon in {0,1}^4}
           (product_{i:epsilon_i=1} B_{i,r}) X_epsilon(s,k).

The empty product is 1. For r=0 only epsilon=0000 contributes, because
B_{i,0}=0. M7 now applies to W_s on the FULL common cube 0<=ka<=s:

    W_{s+r}(k)=R_r(s,k)W_s(k).

This cube statement follows from the factorial argument itself and does not
require choosing j labels or using D_s. Thus all shifted interior source
summands have been expressed in sixteen fixed-color states.

## M16. NEW: outer three-index shells and exact residual

The cube {0,...,s+r}^3 has common cube {0,...,s}^3. Partition its complement
by the first ka>s. Outer shell a has

    kb<=s for b<a;
    ka=s+1,...,s+r;
    kb<=s+r for b>a.

Let V_a(s,r) be the sum on this shell of the ACTUAL shifted source summand
W_{s+r}(k) product_i Z_i(s+r,I_i). These three shells are disjoint and
exhaustive. Define the sixteen rational coefficient functions

    D_epsilon(s,k)=sum_{r=0}^{13}
         a_r(s)R_r(s,k) product_{i:epsilon_i=1} B_{i,r}(s,k).

The target residual is exactly

    (Ahat S)(s)
      =sum_{k1,k2,k3=0}^s W_s(k)
             sum_{epsilon in {0,1}^4} D_epsilon(s,k)X_epsilon(s,k)
       +sum_{r=1}^{13} a_r(s) sum_{a=1}^3 V_a(s,r).       (M16*)

Proof: partition the shifted k-cube, apply M14–M15 only on its common part,
exchange finite sums over r,k,epsilon, and keep the complement explicitly.
No value of H(s,k) for k>s is formed or divided by. M16* is an alternative
to M8; the two are equal by expansion of the same source. They must not be
added together, which would count the boundaries twice.

## M17. NEW: every outer shell has two short incident channels

On outer shell a, ka=s+h with 1<=h<=r. Exactly two of the four channels
are incident to that label: (1,2) for a=1, (2,3) for a=2, (3,4) for a=3.
For either channel let m=max(I). Then m>=s+h and m<=s+r, and

    Z_alpha(s+r,I)=sum_{j=m}^{s+r} t_alpha(I,j).

There are at most r-h+1<=13 terms. In fact each term can be generated from
the nonzero first supported term t(I,m):

    Z_alpha(s+r,I)=t_alpha(I,m)
           *sum_{t=0}^{s+r-m} product_{b=0}^{t-1} u(I,m+b).

Here m>=max(I) by definition, so M12 permits EVERY division in this product.
This formula explicitly creates the first supported term rather than trying
to get it by dividing the zero term at m-1. The first terms themselves are

    t_alpha((k),k)=w_alpha(k)[2k+1][2k]!,
    t_alpha((k,l),m)
      =w_alpha(m)[2m+1][m+k]![m+l]!/([m-k]![m-l]!).

These follow directly from rf(0)=1. Consequently each outer shell can be
expressed with at most two remaining long channel sums, plus bounded sums
of length <=13. The shell label ka itself has at most thirteen choices.
The two nonincident channels may also become short when another incident
label exceeds s; retaining them as actual Z values is still exact.

## M18. NEW: weighted label transport and its support restriction

For k<s, factorial cancellation gives

    H(s,k+1)/H(s,k)
      =-1/([s-k][k+1]^2[s+k+2]).

The sign changes once; the numerator factorial loses [s-k], the two [k]!
denominators each acquire [k+1], and [s+k+1]! acquires [s+k+2]. This divided
law is valid only for k<s. At k=s the next H(s,s+1) is outside the original
source domain and must not be introduced using that quotient.

For k1 shift, the sixteen channel-state transport acts on channels 1 and 2;
for k2 on channels 2 and 3; for k3 on channels 3 and 4. In the bit-product
basis it is the tensor product of the two appropriate L matrices from M13
and identity matrices for the other channels. Multiplication by the H ratio
then gives the weighted-state shift, valid in the interior ka<s.

This constructs local rational shift rules for every state in M16* without
introducing a residual recurrence or assuming that Ahat S=0.

## M19. Exact finite summation by parts and the remaining proof obligation

For any scalar flux Phi(k) on the integer box,

    sum_{k=0}^s (Phi(k+1)-Phi(k))=Phi(s+1)-Phi(0).

For a three-label flux apply this identity while holding the other two
labels fixed, then sum their values from 0 to s. Therefore an explicit
identity of the form

    W_s(k) sum_epsilon D_epsilon(s,k) X_epsilon(s,k)
      =sum_{a=1}^3 (Phi_a(s,k+e_a)-Phi_a(s,k))

would reduce the common-cube part of M16* to six actual faces. It finishes
the proof only if their total plus the explicit outer shells in M16* is
also proved zero. Division-based formulas in M18 cannot be evaluated at
ka=s without a proved boundary extension; use factorial definitions or a
cleared identity there.

**OPEN:** no such Phi_a has been constructed here, and no cancellation of
M16* has yet been proved. The sixteen D_epsilon need not vanish pointwise;
the goal is cancellation after summing the actual states with their actual
boundary terms. Four local channel telescopes alone do not prove this.

## M20. Closed products for the short transports

Put J=s+1 in M14. Telescoping the quantum-odd quotients and applying M4 gives

    P_{i,t}=(-1)^(alpha_i*t)
       *v^(alpha_i*(2J*t+t*(t+1)))
       *[2J+2t+1]/[2J+1]
       *product_{k in I_i}
           ([J+k+t]!/[J+k]!)*([J-k]!/[J-k+t]!).

The exponent uses (J+t)(J+t+1)-J(J+1)=2J*t+t*(t+1). Since k<=s<J, all
factorial arguments are nonnegative and denominator indices positive.
This is exactly M14's P, expressed without t repeated rational factors.

## M21. Twist cancellation in the all-upper state

The twists sum to 2-1+2-3=0. At their common upper index J=s+1,

    product_i w_{alpha_i}(J)=1,
    X_1111(s,k)=[2J+1]^4
                  *product_{a=1}^3 ([J+ka]!/[J-ka]!)^2.

Each label occurs at exactly two adjacent vertices, giving its square.
Multiplying by W_s and using [s+1-k]!=[s+1-k][s-k]! gives

    W_s(k)X_1111(s,k)=c_s [2s+3]^4 product_{a=1}^3 U_s(ka),
    U_s(k)=(-1)^k [s+k+1]!/
                  ([k]!^2 [s-k]! [s+1-k]^2),     0<=k<=s.

All denominator indices s+1-k are positive. Therefore

    sum_{k1,k2,k3=0}^s W_s X_1111
      =c_s [2s+3]^4 (sum_{k=0}^s U_s(k))^3.

M16* contains D_1111(s,k), which may couple labels; this identity does NOT
allow pulling D_1111 outside its sum. For a common transport length t, the
product of all four P factors similarly has no twist phase and equals

    ([2J+2t+1]/[2J+1])^4
       *product_{a=1}^3
          (([J+ka+t]!/[J+ka]!)*([J-ka]!/[J-ka+t]!))^2.

For unequal t_i the phase becomes

    (-1)^(t_2+t_4)
       *v^(sum_i alpha_i*(2J*t_i+t_i*(t_i+1))).

The common J(J+1) exponent still cancels. For each label the factorial factors
are its two incident quotients. After expanding the bounded B factors of
the all-upper state, every fixed tuple of lengths therefore separates into
three factors in the k labels. R_r also separates by label apart from its
common scalar. All length indices satisfy t_i<r<=13.

## M22. Contract the three edge sums exactly

For nonnegative j,l define

    E_s(j,l)=sum_{k=0}^{min(s,j,l)} e_s(j,l,k),
    e_s(j,l,k)=(-1)^k [s-k]![j+k]![l+k]!/
              ([k]!^2 [s+k+1]! [j-k]! [l-k]!).

All factorial arguments are nonnegative. In M6 regroup each k label's two
incident vertex factors with its own H. The three k sums are independent
for fixed j labels. Finite distributivity gives the exact equivalent source

    S(s)=c_s sum_{j1,j2,j3,j4=0}^s
            product_{i=1}^4 (w_{alpha_i}(ji)[2ji+1])
            *E_s(j1,j2) E_s(j2,j3) E_s(j3,j4).

This reduces the seven-index source to four outer labels with three
one-variable kernels, without assuming a named summation theorem.
The initial edge summand is e_s(j,l,0)=1/[s+1]. For k<min(s,j,l),

    e_s(j,l,k+1)/e_s(j,l,k)
      =-[j+k+1][j-k][l+k+1][l-k]
          /([s-k][k+1]^2[s+k+2]).

This combines M18 with the two vertex label shifts in M9. Its denominator
indices are positive in that range; do not divide through k=s. At j=l=s+1,
E_s(j,l)=sum_{k=0}^s U_s(k) by the same factorial cancellation as M21.
Thus edge contraction independently recovers the all-upper cube formula,
including its signs and normalization.

No closed evaluation of E_s or operator-specific cancellation is asserted.
M22 and M16* are alternative exact forms of the same residual problem.

## M23. Lean-guided reduction: evaluate the negative-middle lower face

Inspection of `NegativeFace811.lean` supplies an explicit primitive for the
alpha=-1 two-index channel with second label zero. Its summand is

    L(k,j)=(-1)^j v^(-j(j+1)) [j+k]! rf(j-k)[2j+1].

The extra [j]!rf(j) in the two-index definition is exactly 1. Define

    P(k,j)=-(-1)^j v^(k+1-j^2)[j+k]! rf(j-k-1).

Use the scalar identity, obtained by expanding quantum integers,

    v^(-2j-1)[j+k+1]+[j-k]=v^(-j-k-1)[2j+1].

To check the primitive, expand P(k,j+1)-P(k,j), use the factorial successor
and rf_prev from M4, and factor out
(-1)^j v^(k+1-j^2)[j+k]!rf(j-k). The remaining factor is the left side of
the scalar identity. Multiplying its right side changes the exponent to
k+1-j^2-j-k-1=-j(j+1), giving L(k,j). This proof is global in k,j and never
divides by [j-k]. P(k,0)=0 because rf(-k-1)=0. Finite telescoping now gives

    Z_-1(s,k,0)=P(k,s+1)
      =(-1)^s v^(k+1-(s+1)^2)[s+k+1]! rf(s-k).

This keeps support beyond k=s via rf(s-k)=0. For k<=s, multiply by H(s,k)
and cancel the factorials:

    H(s,k) Z_-1(s,k,0)=d_s gamma_k,
    d_s=(-1)^s v^(-s^2-2s),
    gamma_k=(-1)^k v^k/[k]!^2.

The exponent uses 1-(s+1)^2=-s^2-2s. This is a proved symbolic lower-face
evaluation for every color, not a reconstructed recurrence or sampled zero.

## M24. Lean-guided reduction: sum the positive lower-face transform

`LowerQBinomial811.lean` proves the finite identity needed after M23. Here is
its full primitive derivation in the present notation. Define

    A_j(k)=(-1)^k v^k [j+k]! rf(k)^2 rf(j-k),
    B_j(k)=-(v^(2j+2)+1)/[j+1]
              *(-1)^k [j+k]! rf(k-1)^2 rf(j+1-k).

The two scalar quantum identities behind the calculation are

    [j+k+1][j+1-k]+[k]^2=[j+1]^2,
    v^k([j+k+1]+v^(2j+2)[j+1-k])
      =(v^(2j+2)+1)[j+1].

They follow directly by substituting (v^h-v^-h)/delta and expanding. Divide
the first by [j+1] and combine with the second to obtain

    ((v^(2j+2)+1)/[j+1])
       *([j+k+1][j+1-k]+[k]^2)
      =v^k([j+k+1]+v^(2j+2)[j+1-k]).

All divisions use [j+1], which is nonzero for every j>=0. In
B_j(k+1)-B_j(k), apply M4 to rf(k-1) and rf(j-k), the factorial successor
to [j+k+1]!, and (-1)^(k+1)=-(-1)^k. Factor out
(-1)^k[j+k]!rf(k)^2rf(j+1-k). The displayed scalar identity gives

    B_j(k+1)-B_j(k)=A_{j+1}(k)+v^(2j+2)A_j(k).

The boundary terms B_j(0) and B_j(j+2) are zero, from rf(-1)=0 in each
case. Sum over k=0,...,j+1, retaining the newly supported term k=j+1 of
A_{j+1}. The corresponding A_j term is zero. Thus, for
a_j=sum_{k=0}^j A_j(k),

    a_{j+1}=-v^(2j+2)a_j,    a_0=1,
    a_j=(-1)^j v^(j(j+1)).

The last formula follows by induction and sum_{t=0}^{j-1}(2t+2)=j(j+1).
Unlike assuming Ahat annihilates S, this induction has an independently
proved primitive supplying its recurrence identity.

Expand Z_2(s,k), exchange the finite k,j sums, and use its support k<=j.
The inner k sum is exactly a_j; therefore

    sum_{k=0}^s gamma_k Z_2(s,k)
      =sum_{j=0}^s w_2(j)[2j+1]a_j
      =Z_3(s,0).

The twist multiplies as w_2(j)*(-1)^j v^(j(j+1))=w_3(j).
This reproduces `LowerQBinomialSource811.positive_transform` and, with M23,

    sum_{k=0}^s H(s,k) Z_2(s,k) Z_-1(s,k,0)=d_s Z_3(s,0).

Consequently the actual unweighted k2=0 face of the source collapses to

    sum_{k1,k3=0}^s W_s(k1,0,k3)
          Z_2(s,k1) Z_-1(s,k1,0) Z_2(s,0,k3) Z_-3(s,k3)
      =c_s H(s,0)d_s Z_3(s,0)
           *sum_{k3=0}^s H(s,k3) Z_2(s,k3) Z_-3(s,k3).

Here Z_2(s,0,k3)=Z_2(s,k3) because the zero-label factorial quotient is 1.
Coefficient-weighted faces in M19 may require additional moments; this
formula cannot eliminate an arbitrary weight in k1. It supplies a genuine
closed face and explains the lower-source families already present in Lean.

## M25. Lean-guided reciprocal-factorial face primitive

`LowerFirstQBinomial811.lean` supplies another actual face moment. For j>0,

    T_j(k)=(-1)^k[j+k]!rf(k)rf(k+1)rf(j-k),
    C_j(k)=-(-1)^k[j+k]!rf(k-1)rf(k)rf(j-k)/([j][j+1]).

The scalar balance

    [j+k+1][j-k]+[k][k+1]=[j][j+1]

follows by multiplying out quantum integers. Expand C_j(k+1)-C_j(k) with
M4; rewrite rf(k)=[k+1]rf(k+1). The balance gives
C_j(k+1)-C_j(k)=T_j(k), including k=0 and k=j. C_j(0)=0, whereas
C_j(j)=-T_j(j). Hence

    sum_{k=0}^{j-1} T_j(k)=-T_j(j),
    sum_{k=0}^{j} T_j(k)=0                  (j>0).

At j=0 the last sum is T_0(0)=1, so its j>0 guard cannot be removed.
For j=s+1 this also gives the closed prefix

    sum_{k=0}^s T_{s+1}(k)
      =(-1)^s [2s+2]!/([s+1]!^2[s+2]).

These finite formulas can replace moment sums when their precise weight
matches; they do not identify every source moment with zero.

## M26. What the existing Lean already proves symbolically

The source inspection on 2026-10-05 finds the following reusable structure:

* `WeightedChannelState811.state` is EXACTLY W_s X_epsilon from M15, with
  its bit vector represented as a function Fin 4 -> Fin 2.
* `ChannelColorTarget811.transport_state`, `shifted_term`, and `target_terms`
  already express every shifted source summand in this sixteen-state basis,
  for arbitrary r and labels <=s. The ordered matrix transport in M13–M15
  is therefore reuse of existing symbolic work. The closed B,P formulas
  give its entries explicitly, avoiding repeated 16-by-16 multiplication.
* `ChannelFlux811` evaluates rational row differences against the actual
  states, with all sixteen coordinates accounted for.
* `ChannelFiniteBox811` already proves sum_divergence, box_decomposition,
  and the full retained faces-plus-shell formula. Its regular box is
  k1,k2,k3<s, so its outer shell STARTS at s, whereas M16's common cube is
  k1,k2,k3<=s and its shell starts at s+1. To reuse that proof, move the
  k=s layers of M16 into the shell rather than dropping them. At s=0 its
  strict box is empty and the whole shifted source is a shell.
* `VerifiedSourceRelations49_811.actual_source_relations49` derives 49
  relations on the actual 1319-coordinate source at every natural color.
  Its source profiles are arbitrary; the theorem does not assume their
  transport or the target's vanishing. Its four additional lower symmetry
  relations follow from double-box symmetry and finite primitives.

These statements are characteristic-zero/field-generic symbolic identities,
not repetition of a numerical experiment for different n. Their source
proofs are available for reuse; no new build or independent complete axiom
audit of their transitive imports has been run during the current CAS job.
Finite-field candidate matrices may suggest which combinations to use, but
their substitution into a generic assembly lemma remains an obligation.

## M27. Existing canonical primitives explain the terminal correction

In `SecondSourceTwoPrimitive811`, the two scalar primitives are

    p_0(N,Y)=Y-v^2 N^2,
    p_1(N,Y)=1/Y-1/(v^2 N^2),

with N=v^s, Y=v^(2k2). Let x_k be the ACTUAL serialized 44-coordinate source
and M_k its proved interior shift matrix. For k<s,

    x_{k+1}=M_k x_k,
    (p(Y_{k+1}) e_r^T M_k-p(Y_k)e_r^T)x_k
      =p(Y_{k+1})x_{k+1,r}-p(Y_k)x_{k,r}.

This is just substitution into a flux difference, not a zero assertion.
The canonical construction cancels the matrix pole BEFORE specializing at
k=s. Write its canceled product as C_k, equal to p(Y_{k+1})M_k in the
strict interior. The terminal row is C_s-p(Y_s)I, so finite telescoping gives

    sum_{k=0}^s (C_k-p(Y_k)I)x_k
      =C_s x_s-p(1)x_0.

At the formal next value Y_{s+1}=v^2 N^2 both p primitives are zero.
This does NOT imply C_s=0: the original matrix has a pole there, and its
regularized product may have a nonzero limit. Use the actual canceled row.
`SecondSourceTwoPrimitiveCanonical811.actual_finite` proves exactly this
endpoint formula. The exported projection correction is a scalar linear
combination of these rows with coefficients independent of k2, and
`K811Color2MovingPoleSecondProjectionFinite811.actual_finite` already sums it.

This suggests a concrete manual reduction: replace a physical second-axis
row by its selected-row part plus these proved primitives, then retain their
canonical upper/lower contractions. The equality making that replacement is
STILL missing. The 306 exported rational coefficients and their nonzero
denominators alone do not establish it. The selected module's sparse_binding
is a coordinate bookkeeping equality, not the complete physical projection.

## M28. Raw-to-cleared coefficients and useful backward assembly

`A811StoredOperator.coefficient_normalization` proves that each raw
a_r(v^-2,v^(-2s)) is its stored cleared coefficient at (v^2,v^(2s)) times
the SAME factor

    lambda_s=v^-1914 * v^(-288s),

since maxE=957 and maxJ=144. This factor is nonzero and independent of r.
Thus using the cleared coefficients neither changes which source action
vanishes nor reverses the q convention; it removes a common Laurent unit.

`ProjectedHorner811.raw_readout_from_horner` suggests a further reduction
without expanding fourteen full shifted rows. Fix s and its fourteen
coefficient values a_i(s); set f_i=a_i(s)S(s+i). If actual source functionals
h_i satisfy

    h_13=f_13,     h_i=f_i+h_{i+1} (0<=i<13),

then sum_{i=0}^{13} f_i=h_0 by finite telescoping. Each h_i is allowed to be
nonzero. Prove its step by local source identities and actual boundaries;
do not assume a residual recurrence. The coefficients here stay evaluated
at the FIXED original s, not at s+i. This gives thirteen selected pullback
identities instead of fourteen independently expanded readouts.

The final closure assembler in `ProjectedCertificate811` still takes
ActualPullback, CoefficientClosure, RawReadout, TargetInclusion, initial
invariants and prefix checks as hypotheses. It is a proved CONDITIONAL
assembly theorem; inspecting it does not discharge those hypotheses for the
sampled nine-row candidate. In particular it is not an existing proof of
the final Ahat identity. Its useful contribution is the precise accounting
of the remaining source and coefficient identities, alongside the concrete
face formulas recovered in M23–M27.

## M29. Recovered exact projection certificate: no new search is needed here

Tracing the exported Lean coefficients to their producer finds an existing
CHARACTERISTIC-ZERO check of the projection, not just sampled evidence:

    out/qholo/811_color2_moving_pole_consumer_root/second_four_projection.json

records `exact_four_shape_projection_verified`, with all 44 coordinates
checked as rational functions. The input coefficient field is Q(v,N,Z),
with the remaining index variable Y and shift Y -> v^2 Y. In the producer's
notation its literal identity is

    a * B_ambient
      = b * B_retained + f(v^2 Y) * M(Y) - f(Y).       (M29*)

Here a has 176 entries, b has 130, both B matrices have 44 columns, M is
the original second-source connection, and f is a 44-entry rational flux
row. `aj/bench/certificate_811_four_project_exact.py` constructs b and f
from the stored source chart and then asserts equality of EACH coordinate
of M29*, independently of any source vector or vanishing condition.
Its recorded run took about one second; that is the original report, not
a rerun while Mathematica holds the lane.

`second_four_projection_primitives.json` records exact decomposition of
all 44 flux coefficients as

    f_j(Y)=alpha_j*(Y-v^2 N^2)
              +beta_j*(1/Y-1/(v^2 N^2)).

This is precisely M27's two-primitive family. The coefficients alpha,beta
are independent of Y; the extractor multiplies f_j by Y, checks that its
numerator has degree <=2 and denominator degree zero in Y, extracts the
quadratic and constant coefficients, then verifies the displayed identity.

`second_four_projection_boundaries.json` records another 44 exact terminal
coefficient checks after rational cancellation. It defines

    lower=f(1),
    upper=(f(v^2 Y)M(Y)) evaluated at Y=N^2 AFTER cancellation,

checks the terminal identity, and rejects any residual endpoint denominator
zero. Thus the upper formula is not the invalid specialization 0*M(N^2).

On an actual source with the matching connection, M29* and M27 imply

    sum_{k=0}^s (a B_ambient(Y_k)) x_k
      =sum_{k=0}^s (b B_retained(Y_k)) x_k
         +upper*x_s-lower*x_0,
    Y_k=v^(2k).

This follows by applying the interior equality for k<s and the separately
checked terminal equality at k=s, then summing actual flux differences.
It is the concrete reduction to use for the second-axis readout in the
manual proof. No projection search or interpolation is necessary for this
part: the existing rational coefficient certificate supplies the equation.

A lightweight streaming SHA256 audit in this session confirms the current
source chart matches the projection report's hash
`cd092c82c302064df5cabadfe7fda9c90e58c4e77673105a58995ef87c1bec97`.
All three saved projection, boundary, and primitive artifacts match the
input hashes in `second_projection_lean_export.json`.
`second_projection_lean_readback.json` additionally records exact readback
of all 306 coefficients from the generated Lean banks. This establishes
artifact consistency; the hash check is not a new rational identity replay.

**Status refinement:** M27's missing projection equality is missing as a
kernel binding to the actual physical row, but its rational-function
certificate has ALREADY passed exact external verification. To make it a
completed informal source reduction, use the precise definitions of the
ambient physical row and matrices; do not equate an unrelated source row
to a merely matching sampled vector. To formalize it, replay M29*'s 44
coefficient identities and their semantic bindings, reusing the existing
generic source and canonical finite theorems. It still supplies only this
stage of the complete operator readout, not the full target closure or
Ahat annihilation. This is recovered earlier work, not a claim of a new
completed 44-coordinate kernel proof.

## M30. Explicit comparison of the two formulas

Before this section, M2 translated the overall goal, but later reductions were
mostly stated for the operator action. They were not yet written step by step
as the user's comparison. M30–M35 supply that translation, without asserting
that the still-open cancellation has been proved.

Fix a stored target index n>=13 and set s=n-13. Define INDEPENDENT expressions
using the braid-derived source S on both sides:

    L(n)=S(n),
    H(n)=-sum_{r=0}^{12} a_r(s)S(s+r)/a_13(s).

L is the known symbolic formula; H is the proposed formula assembled from
the lower-index symbolic formulas. No value of S is defined recursively by H.
The target is equality of these expressions, or equivalently

    Delta(n)=L(n)-H(n)
      =S(s+13)+sum_{r=0}^{12} b_r(s)S(s+r)=0,
    b_r(s)=a_r(s)/a_13(s),    b_13(s)=1.                 (M30*)

M3 proves the denominator nonzero at every s>=0. Multiplying by a_13(s)
recovers the operator action; dividing any independently proved identity for
that action gives a comparison identity. Division does not prove vanishing.
The coefficients of H are -b_r; the coefficients of the difference are +b_r.

With dimension indexing S(t)=J(t+1), this compares J(N) at N=n+1>=14,
using base s=N-14. With the repository's stored zero-based convention, the
target index is n>=13. This is only an indexing conversion.

## M31. Translate all interior shifts to the same source states

Apply M14 independently to L=S(s+13) and to each S(s+r) in H. On the common
cube 0<=ka<=s their respective summands are

    L: W_s R_13 product_i(z_i+B_{i,13}tau_i),
    H: -W_s sum_{r=0}^{12} b_r R_r product_i(z_i+B_{i,r}tau_i).

Subtract and distribute the products. Define

    C_epsilon=R_13 product_{i:epsilon_i=1}B_{i,13}
        +sum_{r=0}^{12} b_r R_r product_{i:epsilon_i=1}B_{i,r}.

The common-domain difference is exactly

    sum_{k1,k2,k3=0}^s W_s(k) sum_epsilon C_epsilon(s,k)X_epsilon(s,k).

C_epsilon=D_epsilon/a_13(s) from M16. M14 and M20's explicit short B and
factorial-product P formulas apply without modification. This puts both
formulas in the SAME actual states; it does not assert C_epsilon=0.

## M32. Retain the additional domains of BOTH formulas

L's cube ends at s+13, whereas the r-th source in H ends at s+r. Using M16's
three actual outer shells, the complete comparison is

    Delta(n)=sum_{k1,k2,k3=0}^s W_s(k)
                     sum_epsilon C_epsilon(s,k)X_epsilon(s,k)
       +sum_{a=1}^3 V_a(s,13)
       +sum_{r=1}^{12} b_r(s)sum_{a=1}^3 V_a(s,r).      (M32*)

The first shell sum comes from L. Subtracting H gives the plus b_r signs of
the last terms. The r=0 term has no shell. M17's short supported-channel
formulas apply on each shell, without dividing an unsupported H(s,k).

The alternative seven-variable comparison, by M8, is

    Delta(n)=sum_{D_s} T_s*(R_13+sum_{r=0}^{12}b_r R_r)
       +sum_{i=1}^4 sum_{shell_i(s,13)} T_{s+13}
       +sum_{r=1}^{12} b_r sum_{i=1}^4 sum_{shell_i(s,r)} T_{s+r}.

This is the running normalized CAS target divided by a_13(s); their zero
sets agree because the divisor is nonzero. The running script still uses the
undivided target. No script edit or restart is claimed by this translation.

## M33. Translate the existing face and projection identities

M23–M25 hold at EVERY natural color. Apply them at s+13 on L and separately
at s+r on each source in H, retaining their respective color arguments.
For example M24's unweighted k2=0 source face is

    Face(t)=c_t H(t,0)d_t Z_3(t,0)
                      *sum_{k=0}^t H(t,k)Z_2(t,k)Z_-3(t,k).

If that face occurs in the comparison, its contribution is
Face(s+13)+sum_{r=0}^{12}b_r(s)Face(s+r), with any original orientation signs
and weights retained. It need not vanish separately; an arbitrary k-dependent
weight cannot be removed using the unweighted face formula.

M29's projection is a rational row equality BEFORE any vanishing assertion.
Its actual finite-source reduction replaces the matching row contraction by
the retained-row contraction plus upper*x_s-lower*x_0. Divide this exact
equality by a_13(s) to reduce Delta(n). That fixed factor is independent of
the summed k, so it scales BOTH endpoint terms as well as the interior.
Alternatively reduce each of the fourteen independent source formulas at its
own color and multiply by b_r(s). The coefficient evaluation remains the
FIXED original base s, never s+r. Both uses follow from finite linearity.
Their missing actual-row bindings remain obligations after normalization.

## M34. Translate cleared coefficients and backward assembly

M28 proves a_r(s)=lambda_s*tilde_a_r(s) with the same nonzero lambda_s for
every r. Therefore the forward formula can use the existing cleared bank:

    b_r(s)=tilde_a_r(s)/tilde_a_13(s),
    Delta(n)=cleared_source_action(s)/tilde_a_13(s).

The cleared leading coefficient is nonzero because a_13 and lambda_s are.
This changes neither formula and assumes no recurrence for S.

Normalize M28's backward source functionals by the fixed tilde_a_13(s).
Their terminal functional is L(n)=S(s+13); each preceding step adds
b_i(s)S(s+i); the resulting initial functional is exactly Delta(n).
Thus the Horner assembler becomes an assembler for the formula difference.
Its independently proved source pullbacks still must be supplied; dividing
the conditional theorem does not discharge them.

## M35. What this translation establishes and what remains

The remaining claim is that the explicit expression M32* is zero for every
s>=0: the independent Jones source formula L(n) equals the proposed H(n).
The leading guard, all common-domain shifts, both additional domains, face
identities, projection reductions, coefficient clearing and backward assembly
are now explicitly translated into this comparison.

The complete cancellation and missing actual-source/coefficient bindings are
NOT proved here. This is not a sequence defined by the guessed recurrence.
Equivalence with the operator action lets us reuse prior algebra; it does not
make the unresolved identity automatic or make CAS simplification cheaper
merely by dividing it by the leading coefficient.

## M36. NEW HAND PROOF: closed upper-edge kernel by partial fractions

This is a new completed symbolic summation, not a translation of an assumed
annihilation law. It applies to M22's actual edge kernel and will be used on
upper vertex boundaries in the comparison. For 0<=ell<=s, the claim is

    E_s(s,ell)=(-1)^ell [s]!^2/([s-ell]![s+ell+1]!).     (M36*)

By symmetry the same expression is E_s(ell,s). A preliminary small exact
rational test at v=2 checked all 15 pairs with s<=4 and found agreement.
That test only suggested the identity. The proof below is over Q(v), for
arbitrary s and ell, and does not use those values or Jones colors.

Step 1: cancel the factorials in each supported summand of M22. Since
k<=ell<=s, all canceled factors are nonzero and nonnegative-index:

    E_s(s,ell)=sum_{k=0}^ell c_k/[s+k+1],
    c_k=(-1)^k [ell+k]!/([k]!^2[ell-k]!).

Specifically, [s-k]! cancels its denominator, and
[s+k]!/[s+k+1]!=1/[s+k+1]. No support term is lost.

Step 2: prove the following rational-function identity in an INDEPENDENT
variable T over Q(v):

    sum_{k=0}^ell c_k v^k/(T v^(2k)-1)
      =(-1)^ell v^(ell(ell+1))
          *product_{h=1}^ell(T v^(-2h)-1)
          /product_{m=0}^ell(T v^(2m)-1).               (M36a)

Let D(T)=product_{m=0}^ell(T v^(2m)-1). After multiplying M36a by D,
both sides are polynomials of degree at most ell. The ell+1 roots
T_k=v^(-2k) are distinct because v is indeterminate. It therefore suffices
to prove equality at each T_k; a nonzero polynomial of degree <=ell cannot
have ell+1 distinct roots.

Step 3: at T_k, every left summand except k contains the vanishing factor
(T v^(2k)-1). Equality at that root is equivalent to

    c_k v^k
      =(-1)^ell v^(ell(ell+1))
          *product_{h=1}^ell(v^(-2(k+h))-1)
          /product_{0<=m<=ell,m!=k}(v^(2(m-k))-1).       (M36b)

All factors divided here are nonzero since m!=k. Use

    v^(2a)-1=delta v^a[a],
    v^(-2a)-1=-delta v^(-a)[a]              (a positive).

The numerator product in M36b is

    (-1)^ell delta^ell
      *v^(-ell*k-ell(ell+1)/2) [k+ell]!/[k]!.

Split its denominator product into m<k and m>k. It becomes

    (-1)^k delta^ell
      *v^(-k(k+1)/2+(ell-k)(ell-k+1)/2) [k]![ell-k]!.

Including M36b's initial prefactor, the sign is
(-1)^(ell+ell-k)=(-1)^k. Its exponent simplifies to

    ell(ell+1)-ell*k-ell(ell+1)/2
       +k(k+1)/2-(ell-k)(ell-k+1)/2 = k.

Its factorial quotient is [k+ell]!/([k]!^2[ell-k]!). Thus the right side
is exactly c_k v^k. This proves the ell+1 polynomial evaluations, hence
M36a as a rational-function identity. Empty products handle ell=0.

Step 4: specialize T=z^2 with z=v^(s+1), and multiply M36a by delta*z.
Every denominator factor is now v^(2(s+k+1))-1, which is nonzero for s>=0.
Since

    1/[s+k+1]=delta*z*v^k/(z^2 v^(2k)-1),

the left side is the desired edge sum. The factorial expression on M36*'s
right is

    (-1)^ell product_{h=1}^ell[s+1-h]
                    /product_{h=0}^ell[s+1+h].

Rewrite [s+1-h]=z^-1 v^h(z^2 v^(-2h)-1)/delta and
[s+1+h]=z^-1 v^-h(z^2 v^(2h)-1)/delta. Their quotient has prefactor
(-1)^ell delta*z*v^(ell(ell+1)) and precisely M36a's product quotient.
It is therefore the specialized right side. M36* follows.

The range ell<=s is essential to this factorial form. Do not extend it to
negative factorial arguments or to a kernel with unsupported color indices
by silently canceling the rf zero extension. All divisions used in the
proof have been justified over Q(v), and the induction-free polynomial
root argument supplies the full arbitrary-index identity.

## M37. Apply the new identity to actual upper boundaries of L-H

In M22 write g_alpha(j)=w_alpha(j)[2j+1]. Its four-index summand at color t
is c_t product_i g_{alpha_i}(ji) times its three edge kernels. Define

    K_t(ell)=(-1)^ell[t]!^2/([t-ell]![t+ell+1]!),   0<=ell<=t.

By M36, setting the first vertex label j1=t gives its exact contribution

    Upper1(t)=c_t g_2(t)
       *sum_{j2,j3,j4=0}^t
          g_-1(j2)g_2(j3)g_-3(j4)
          *K_t(j2)E_t(j2,j3)E_t(j3,j4).

The entire k1 edge sum has disappeared. Setting the last label j4=t gives

    Upper4(t)=c_t g_-3(t)
       *sum_{j1,j2,j3=0}^t
          g_2(j1)g_-1(j2)g_2(j3)
          *E_t(j1,j2)E_t(j2,j3)K_t(j3).

For the second label j2=t, both adjacent edge sums evaluate. Finite
distributivity separates the first label sum completely:

    Upper2(t)=c_t g_-1(t)
       *(sum_{j1=0}^t g_2(j1)K_t(j1))
       *(sum_{j3,j4=0}^t
             g_2(j3)g_-3(j4)K_t(j3)E_t(j3,j4)).

For j3=t, the reflected statement is

    Upper3(t)=c_t g_2(t)
       *(sum_{j1,j2=0}^t
             g_2(j1)g_-1(j2)E_t(j1,j2)K_t(j2))
       *(sum_{j4=0}^t g_-3(j4)K_t(j4)).

These are actual faces of the four-index source. They include intersections
if added naively. To use them in a disjoint shell, retain the first-exceeding
label restrictions from M8; apply M36 at j_i=t and keep any restricted ranges
on the other labels. For the original source j_i always ranges 0..t, so every
K argument obeys its proved guard. A layer j_i<t cannot be treated as this
upper edge of E_t by replacing t with j_i.

Translate each reduction to the formula comparison by applying it at t=s+13
for L and t=s+r for each lower-color source, with coefficients b_r(s), as in
M33. Coefficient weights independent of a contracted edge index can be kept
outside its sum. If a weight depends on that index, M36 does not evaluate
the weighted sum without a further identity. The complete Delta cancellation
still remains, but these upper-face terms now have proved simpler formulas.

## M38. NEW HAND PROOF: all near-upper edge rows reduce to short closed sums

M36 extends to every row a fixed distance d from the upper edge. This is
particularly useful because the moving j-shells in M32 have d<=12. Define
K_m(ell) by M37 for ell<=m and define it to be zero for ell>m. For
0<=d<=t and 0<=ell<=t, the exact claim is

    E_t(t-d,ell)=sum_{r=0}^d A_{t,d,r} K_{t-r}(ell),
    A_{t,d,r}=(-1)^(d-r)[2t-r+1]!/
                 ([2t-r-d+1]![r]![d-r]!).              (M38*)

Every factorial index here is nonnegative; in fact 2t-r-d+1>=1.
No guessed recurrence is used in this identity.

Step 1: compare the summand to the upper-edge summand. With the coefficients
c_k=(-1)^k[ell+k]!/([k]!^2[ell-k]!) of M36, factorial cancellation gives

    E_t(t-d,ell)=sum_{k=0}^ell
       c_k/[t+k+1] product_{h=0}^{d-1}[t-k-h]/[t+k-h].  (M38a)

For k<=t-d this is the supported factorial formula. If t-d<k<=ell<=t,
the product has a zero factor at h=t-k, which lies in 0,...,d-1. Thus the
extra terms are zero, exactly matching the original rf support cutoff.
All divided indices t+k-h are >=t-d+1>0. Extending the sum to ell is
therefore justified by a CLEARED support zero, not a negative factorial.

Step 2: set u=v^(2k), T=v^(2t+2), and A_h=v^(2(t-h)). Then

    [t-k-h]/[t+k-h]=(A_h-u)/(A_h*u-1),
    1/[t+k+1]=delta*v^(t+1)*v^k/(T*u-1).

Define the proper rational function of the independent variable u

    f_d(u)=product_{h=0}^{d-1}(A_h-u)
                /((T*u-1)product_{h=0}^{d-1}(A_h*u-1)).

Its d+1 denominator parameters are B_m=v^(2m+2), with m=t-d,...,t,
all nonzero and distinct. Partial fractions give

    f_d(u)=sum_{m=t-d}^t theta_m/(B_m*u-1),
    theta_m=product_{h=0}^{d-1}(A_h-B_m^-1)
                   /product_{p=t-d,...,t,p!=m}(B_p/B_m-1). (M38b)

Proof: multiply by the common denominator. Both numerator polynomials have
degree <=d; evaluate at its d+1 distinct roots u=B_m^-1. Only the m-th
summand survives and yields the displayed theta. This proves the rational
identity, including d=0.

Step 3: substitute M38b into the finite sum M38a and exchange its two finite
sums. M36a gives the inner sum at B_m. Specifically,

    delta*v^(m+1) sum_{k=0}^ell c_k*v^k/(B_m*v^(2k)-1)
      =K_m(ell).

For ell<=m this is M36. For ell>m, the product numerator in M36a has its
zero factor at h=m+1, whereas its denominator factors are all nonzero;
therefore the sum is zero, agreeing with the definition of K_m. Hence

    E_t(t-d,ell)=sum_{m=t-d}^t v^(t-m)theta_m K_m(ell).  (M38c)

Step 4: write m=t-r, 0<=r<=d, and simplify each coefficient. Use

    A_h-B_m^-1=delta*v^(t-h-m-1)[t-h+m+1],
    B_p/B_m-1=delta*v^(p-m)[p-m].

Negative differences p-m cause no division by zero; use [-a]=-[a]. The
denominator quantum product is

    product_{p=t-d,...,t,p!=m}[p-m]
      =(-1)^(d-r)[r]![d-r]!.

The numerator quantum product is

    product_{h=0}^{d-1}[t-h+m+1]
      =[2t-r+1]!/[2t-r-d+1]!.

The remaining exponent, including v^(t-m), is

    (t-m)+d(t-m-1)-d(d-1)/2
       -((d+1)(t-m)-d(d+1)/2)=0.

All delta powers cancel, leaving precisely A_{t,d,r}. This proves M38*.
For d=1 the explicit first correction is especially simple:

    E_t(t-1,ell)=[2t]K_{t-1}(ell)-[2t+1]K_t(ell), t>=1.

This is a completed arbitrary-color identity with at most d+1 terms.

## M39. NEW HAND PROOF: those short rows are bounded-degree moments

The K values in M38 can all be expressed against K_t, with their support
zeros retained. For r<=t and ell<=t, factorial cancellation gives

    K_{t-r}(ell)=K_t(ell) P_r(t,ell),
    P_r(t,ell)=product_{h=0}^{r-1}
           [t-ell-h][t+ell+1-h]/[t-h]^2.               (M39a)

If ell<=t-r, use the factorial products directly. If ell>t-r, the product
contains its zero factor at h=t-ell in 0,...,r-1 and both sides are zero.
The denominators [t-h] are always positive-index, even when r=t.

Apply the scalar balance from M25 with j=t-h and k=ell:

    [t-ell-h][t+ell+1-h]=[t-h][t-h+1]-[ell][ell+1].

It follows that P_r is a degree-r polynomial in the scalar
Lambda_ell=[ell][ell+1], explicitly

    P_r(t,ell)=product_{h=0}^{r-1}
          ([t-h][t-h+1]-Lambda_ell)/[t-h]^2.

Therefore define the explicit polynomial

    R_{t,d}(X)=sum_{r=0}^d A_{t,d,r}
          product_{h=0}^{r-1}([t-h][t-h+1]-X)/[t-h]^2.

M38–M39 now give the exact compact edge formula

    E_t(t-d,ell)=K_t(ell) R_{t,d}(Lambda_ell).           (M39*)

Its degree is exactly d: only r=d supplies degree d, and its leading
coefficient is (-1)^d A_{t,d,d}/product_{h=0}^{d-1}[t-h]^2, nonzero.
The identity remains valid at every natural label ell<=t, including all
support edges. There is no sampling or finite-field argument in this proof.

## M40. Apply the bounded-degree formula to EVERY moving vertex shell

In M32's seven-variable alternative, a shell label j_i is in
s+1,...,s+r at the shifted color t=s+r. Set d=t-j_i. Then

    0<=d<=r-1<=12.

After the exact edge contraction M22, each edge incident to that vertex is
E_t(j_i,ell) or its symmetric version, where ell is its neighboring vertex
label and 0<=ell<=t. M39 applies uniformly. A shell at endpoint vertex i=1
or 4 therefore replaces its single incident kernel by
K_t(ell)R_{t,d}(Lambda_ell), a moment polynomial of degree <=12. At vertex
i=2 or 3, both incident kernels reduce, one for each neighboring label,
each with the same d and each of degree <=12.

This is stronger than M37's d=0 faces: it covers every layer in every moving
j-shell needed by the order-thirteen formula comparison. The first-exceeding
label partition from M8 remains disjoint, and its restrictions on other
labels are retained. This procedure reduces actual sums, not only hypothetical
flux faces, and does not insert any annihilation assumption.

On a common neighboring-label range ell<=s the upper kernel itself also
has a short exact color ratio, for r>=0:

    K_{s+r}(ell)/K_s(ell)
      =product_{h=1}^r [s+h]^2/([s-ell+h][s+ell+1+h]).   (M40a)

Derive it directly from K's factorial definition. Every denominator index
is positive because ell<=s. This puts those shell moments at the common
base color, if useful for comparison. Labels ell>s must be kept in their
own bounded domains; do not divide by the zero-extended K_s there.

The full moving-shell part of Delta now has an explicit bounded-degree
moment description (degrees <=12), rather than long incident edge sums.
What remains is matching and canceling those moment expressions with the
interior comparison. M40 does not assert that the shell sums vanish separately.

Transcription audit after the hand derivation: exact Fraction arithmetic at
v=2 and v=3/2 checked M38* and M39* against the defining factorial edge sum
for every t<=5, every d<=t, and every ell<=t (182 cases), including ell>t-r
zero-support terms. All three expressions agreed. These checks computed no
Jones values, used no finite field, and are not the proof for arbitrary indices;
that proof is the two partial-fraction arguments and product cancellation above.

## CAS record and checks to preserve

The running command is the repository memory guard around
`wolframscript -file out/qholo/811_direct_symbolic/prove_normalized_unbounded.wl`.
It has no time bound and uses `TimeConstraint -> Infinity`. The guard retains
its normal 6 GiB process-family physical-footprint cap and swap/pressure
cutoffs. Its log is `out/qholo/811_direct_symbolic/normalized_unbounded.log`.
At this document's initial checkpoint it had assembled 4585756 expression
leaves and was still running at approximately 624 MB, without swap growth.

The preceding 180-second direct and 120-second normalized simplifications
timed out without a zero result. Neither timeout proves or disproves the
identity. Every one of the fourteen factored operator coefficients was
expanded and checked against the raw coefficient before those runs.

If the CAS returns zero, preserve its exact expression/result, input hash,
assumptions, and any derivation it exposes. A bare zero is useful evidence
but does not itself supply a kernel proof of the quantified finite sums.
For Lean the reductions here require finite-sum distributivity, factorial
and rf identities, polynomial/rational scalar equalities, support inequalities,
and an explicit remaining cancellation certificate. No new Lean expansion
is authorized by this document while that cancellation remains unknown.

## Source provenance

* Raw operator and exact leading envelope: `out/qholo/8_11_ahat.json`,
  `aj/bench/certificate_811_forward_identity.py`.
* Held source and operator assembly:
  `aj/bench/certificate_811_direct_symbolic.wl`.
* Exact normalized common domain and four j-shells:
  `aj/bench/certificate_811_direct_shift_normalization.wl`.
* Independent Jones source:
  `lean/JonesRec/Holonomic/ChannelNetwork811.lean`, `jones_channel_source`.
* One-index pointwise telescopes and boundary:
  `lean/JonesRec/QSeries/TwistedChannel.lean`, `first_scalar`,
  `first_pointwise`, `first_recurrence`;
  `lean/JonesRec/QSeries/TwistedChannelForward.lean`, `source_k_chart`,
  `term_j_cleared`, `term_j_forward`.
* Two-index versions:
  `lean/JonesRec/QSeries/TwoIndexChannelFirst.lean` and
  `lean/JonesRec/QSeries/TwoIndexChannelForward.lean`.

M1–M8 consolidate the earlier derivation in
`out/qholo/811_direct_symbolic/INFORMAL_PROOF.md`. M9–M13 spell out existing
local algebra for this manual proof. M14–M22 are the subsequent hand reduction;
M23–M29 translate and connect the existing Lean work after the user's request
to inspect it. The explicit local primitives are recorded in full, with guards
and endpoint terms, rather than merely relying on theorem names.
M30–M35 explicitly translate these reductions to the difference between the
independent symbolic Jones formula and the proposed recurrence formula.
M36 is a new hand proof of the upper-edge finite summation; M37 applies it
to source boundaries in that comparison.
M38–M40 extend it to all near-upper rows and prove a degree-twelve moment
bound for the actual order-thirteen moving vertex shells.
The operator-specific cancellation remains open. No new kernel build has
been claimed.
