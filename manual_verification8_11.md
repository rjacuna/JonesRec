# Manual verification of the stored 8_11 annihilator

Started 2026-10-05. This is the persistent derivation record, intended to
support the eventual Lean proof. Stable labels below distinguish elementary
identities from the operator-specific cancellation that is still open.
No recurrence for the Jones sequence is assumed in this derivation.
Terminology for the resumed task: M30–M89 use H(n) for the ONE-STEP
predictor whose inputs are actual S values. The user's recursively generated
H, using only thirteen initial S values, is defined separately in M90.
M91–M93 give its exact unfolding and relate its error to that one-step
difference. This distinction is about the definitions, not an extra premise
assuming that the reconstructed operator annihilates Jones.
No new Lean proof, finite-field experiment, or Jones-color verification is
being run. Existing correctness of the Jones source is used.

**Current conclusion (2026-10-05, through M140): L=H_rec is NOT proved.**
The remaining central step is the PARTICULAR stored operator's coefficient
cancellation over Q(q,N), with N=q^s. The manual reductions below turn it
into explicit single-sum and endpoint identities; none sets that error to
zero by assumption. No solver or Lean maturity milestone is claimed.

The current route, in dependency order, is:

| Sections | Completed derivation or remaining obligation |
| --- | --- |
| M3, M90–M93 | Nonzero leading coefficient; thirteen-seed recursion; explicit path/matrix unfolding of H_rec; exact global error formula. |
| M95–M120 | Actual twelve-component source; spectral gauge; first-label reduction to forty moments and two supported top values. |
| M121–M127 | Exact second-label shift of those forty-two quantities, including its guards, small-block inverse, and three finite poles. |
| M123–M124 | Substitution into L-H_rec and complete moving-domain accounting. The added rectangles and corner are included. |
| M128–M129 | Second-label reduction with every upper contribution retained; a proved H-denominator and degree bound for the actual target row. |
| M130–M132, M135 | All forty-two upper values expressed using seven explicit scalar sequences; those seven have proved color updates from their own finite definitions. |
| M136 | Four exact source zero relations, their unit-pivot projection, and their compatibility with the second-label shift. |
| M133, M136–M137 | A sufficient final certificate family and exact verification equations: 456 equations at twelve H values and seven upper equations, with 86 unknowns. **The final cancellation solve has not run.** |
| M134 | Available specialization-guard tools, to apply to an actual rational certificate once obtained. |

For the user's formula comparison, start with M90–M93, then M123–M124.
The final required identity is M136d with the enlarged primitive M137b.
A successful rational(q,N) pilot alone would not prove it over Q(q,N).
The old unbounded Mathematica job and the queued rational-parameter pilot
were both stopped at the user's explicit instruction. The replacement
M139 computation supplies the ACTUAL stored coefficients to Mathematica
and keeps all parameters symbolic. Its result, the final cancellation,
and any certificate-specific denominator guards remain distinct obligations.

Earlier routes are retained as derivation history: M14–M28 use sixteen
channel states and recover lower-face corrections from Lean; M53–M64
contract the negative middle and outer leaves; M82–M89 reduce the older
one-step comparison. M95–M114 simplify the direct common-square source
and evaluate its weighted G_(1,2,1) contribution. Their historical lists
of missing pieces are superseded by the current status above, while their
displayed identities and proofs remain part of this record.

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

## M41. NEW HAND REDUCTION: the edge kernel is a Newton polynomial kernel

Write Lambda_j=[j][j+1] and beta=v+v^-1. Define the ordinary polynomial

    P_k(X)=product_{h=0}^{k-1}(X-Lambda_h),   P_0=1.

The quantum balance from M25 gives

    Lambda_j-Lambda_k=[j+k+1][j-k].

Together with M9's global incident-label shift and initial value
[j]!rf(j)=1, this proves by induction on k

    [j+k]!rf(j-k)=P_k(Lambda_j)             (j,k>=0).

This polynomial is automatically zero when k>j, because its product then
contains X-Lambda_j. Thus no divided support law has been introduced.
For j,ell<=t the exact edge formula becomes

    E_t(j,ell)=sum_{k=0}^t H(t,k)P_k(Lambda_j)P_k(Lambda_ell). (M41*)

Its symmetry is immediate. For fixed ell, it is a polynomial of degree
ell in Lambda_j: terms k>ell vanish, and the degree-ell coefficient
H(t,ell)P_ell(Lambda_ell)=H(t,ell)[2ell]! is nonzero.
Also E_t(0,ell)=1/[t+1] for every ell<=t.

## M42. NEW HAND PROOF: a self-adjoint finite difference equation

For functions on the grid 0,...,t define

    (D_t f)(j)=a_j(f(j+1)-f(j))+c_j(f(j-1)-f(j)),
    a_j=[j+1]^2[t-j][t+j+2]/([2j+1][2j+2]),
    c_j=[j]^2[t-j+1][t+j+1]/([2j][2j+1])    (j>=1),
    c_0=0.

At j=0 omit the backward term; at j=t omit the forward term since a_t=0.
All actually divided quantum integers have positive index. This operator
is derived for the edge kernel; it is not the guessed Jones operator Ahat.

A discarded intermediate coefficient choice used only [j+1] and [j] in
the numerators of a,c, rather than their squares. It fails the coefficient
of [t+1]^2 in the calculation below and was rejected before any conclusion.
The squares are necessary for both the eigenidentity and the adjoint relation.

For k>=1 define b_k=[k]^2[t-k+1][t+k+1]. The exact polynomial action is

    D_t(P_k(Lambda_j))
      =-Lambda_k P_k(Lambda_j)+b_k P_{k-1}(Lambda_j).   (M42a)

For k=0 the action is zero. Here is the complete scalar derivation for
j>=k>=1. The factorial shifts give

    (P_k(Lambda_{j+1})-P_k(Lambda_j))/P_k(Lambda_j)
      =([j+k+1]-[j+1-k])/[j+1-k],
    (P_k(Lambda_{j-1})-P_k(Lambda_j))/P_k(Lambda_j)
      =([j-k]-[j+k])/[j+k].

Use [a+b]-[a-b]=[b](v^a+v^-a), and
[2a]=[a](v^a+v^-a), to simplify the divided action to

    [k]/[2j+1]
      *([j+1][t-j][t+j+2]/[j+1-k]
         -[j][t-j+1][t+j+1]/[j+k]).

Put p=[j], q=[j+1], r=[k], h=[k-1], u=[k+1],
A=[j+k], B=[j+1-k], O=[2j+1], S=[t+1]^2. Direct quantum-integer
product identities, each obtained by substituting the definition in M4, are

    qA-pB=Or,          pA-qB=Oh,
    p^2+q^2=beta*p*q+1,
    h+u=beta*r,        r^2-hu=1,
    AB=p*q-hr,
    [t-j][t+j+2]=S-q^2,
    [t-j+1][t+j+1]=S-p^2,
    [t-k+1][t+k+1]=S-r^2.

In particular

    q^3 A-p^3 B
      =(p^2+q^2)(qA-pB)-pq(pA-qB)
      =O*((beta*p*q+1)r-pqh)
      =O*(r+pqu)
      =O*(r^3+uAB),

where the last equality uses AB=pq-hr and r^2-hu=1. It follows that

    q(S-q^2)A-p(S-p^2)B
      =O*(r(S-r^2)-uAB).

Divide by OAB and multiply by r. The resulting action ratio is

    -ru+r^2(S-r^2)/AB
      =-Lambda_k+b_k/(P_k(Lambda_j)/P_{k-1}(Lambda_j)),

since P_k/P_{k-1}=[j+k][j-k+1]=AB. This proves M42a on j>=k.

At j=k-1, P_k vanishes but its next value is [2k]!; the backward value
also vanishes. Thus M42a reduces to
a_{k-1}[2k]!=b_k[2k-2]!, true from the displayed a coefficient. At
j<k-1 all three P_k values and P_{k-1} are zero. For k=1,j=0 the same
boundary calculation applies without a backward value. These cases prove
M42a globally on the finite grid without dividing by a support zero.

Apply M42a to the finite expansion M41*. M18's exact coefficient ratio gives

    b_{k+1}H(t,k+1)=-H(t,k)             (k<t),
    P_{k+1}(Lambda_ell)=(Lambda_ell-Lambda_k)P_k(Lambda_ell).

Consequently each P_k coefficient, for k<t, becomes
-Lambda_ell*H(t,k)P_k(Lambda_ell). The last coefficient k=t also has that
value: its possible difference contains P_{t+1}(Lambda_ell)=0 for ell<=t.
Therefore the actual edge eigenidentity is

    D_t(E_t(j,ell))=-Lambda_ell E_t(j,ell),    0<=j,ell<=t. (M42*)

It follows directly from the source's finite polynomial expansion, without
an assumed recurrence for any Jones sequence or for Delta.

## M43. NEW HAND PROOF: exact orthogonality and normalization

Set w_j=[2j+1]. The difference coefficients obey

    w_j a_j=w_{j+1}c_{j+1}                    (0<=j<t).

Both sides are [j+1]^2[t-j][t+j+2]/[2j+2]. Pair adjacent finite terms,
using a_t=c_0=0, to prove the self-adjoint identity

    sum_{j=0}^t w_j f(j)(D_t g)(j)
      =sum_{j=0}^t w_j g(j)(D_t f)(j).                (M43a)

Equivalently the difference of the two sums is a sum of adjacent fluxes
a_j*w_j*(f(j)g(j+1)-f(j+1)g(j)) and its negative shifted counterpart;
the internal terms cancel and both external coefficients are zero.

Use f=E_t(.,ell), g=E_t(.,m), and M42*. Distinct natural eigenvalues
Lambda_ell and Lambda_m have nonzero difference by the exact product
Lambda_ell-Lambda_m=[ell+m+1][ell-m]. The first index is positive and
the second is a nonzero integer; M4 makes both factors nonzero in Q(v).
This also handles ell=0 or m=0, where Lambda_0 itself is zero. Hence

    sum_j w_j E_t(j,ell)E_t(j,m)=0        (ell!=m).

To prove the diagonal norm, let E be the symmetric finite kernel matrix and
W the diagonal matrix of w_j. We have just proved EWE is diagonal. Therefore
D=EWEW is diagonal, and D commutes with EW because D=(EW)^2. Its (0,ell)
entry gives D_0*E(0,ell)*w_ell=D_ell*E(0,ell)*w_ell. The factors
E(0,ell)=1/[t+1] and w_ell are nonzero, so every D_ell equals D_0.

Finally [j+1]^2-[j]^2=[2j+1], so finite telescoping yields
sum_j w_j=[t+1]^2. Since E(j,0)=1/[t+1], D_0=1. We have proved

    sum_{j=0}^t [2j+1]E_t(j,ell)E_t(j,m)
      =if ell=m then 1/[2ell+1] else 0,               (M43*)
    EWEW=I.

All arguments are over Q(v); the normalization uses actual finite sums and
the row-zero formula, not positivity or a chosen real value of v.

## M44. NEW HAND CONSEQUENCE: exact low- and upper-moment selection

For a<=t and any polynomial p of degree <=a in Lambda_j, M41's polynomials
E_t(j,ell), ell=0,...,a, form a basis of that polynomial space. Orthogonality
therefore gives

    sum_j [2j+1]p(Lambda_j)E_t(j,ell)=0          if ell>a.

M39's degree-d polynomials R_{t,d}, d=0,...,a, also form a basis. Since
K_t(j)R_{t,d}(Lambda_j)=E_t(t-d,j), orthogonality similarly gives

    sum_j [2j+1]K_t(j)p(Lambda_j)E_t(j,ell)=0  if ell<t-a. (M44*)

Thus an UNTWISTED upper-edge moment of degree <=12 selects only the last
thirteen edge coordinates (or the whole grid when t<12). These exact zeros
can be used where that weight actually occurs. The Jones source has twist
weights w_alpha(j), so M44 cannot be applied by discarding them. The next
section explicitly accounts for their contribution.

## M45. NEW HAND REDUCTION: exact polynomial contributions of the twists

Let omega_alpha(j)=(-1)^(alpha*j)v^(alpha*j*(j+1)). Its shifts are
omega(j+1)/omega(j)=(-1)^alpha*v^(2alpha*(j+1)), and
omega(j-1)/omega(j)=(-1)^alpha*v^(-2alpha*j). Hence, from D_t's definition,

    D_t omega_alpha(j)=omega_alpha(j) T_alpha(Lambda_j;S),
    S=[t+1]^2,

for the four twists used by the source. The resulting explicit polynomials
(same alpha=2 formula for both positive vertices) are

    T_-1(X;S)=v^-2 X+v^-1(1-S),
    T_2(X;S)=-v^3 delta^2 X^2
                +(v^2 delta^2 S-2v^3 delta)X+v^2 delta(S-1).

For alpha=-3 put U=delta^2 X+beta and write its degree-three polynomial as

    T_-3(X;S)
      =-S*(v^-3(U^2-1)-2v^-2 U+2v^-1)
        +delta^-2*(v^-4(U^3-2U)-4v^-3(U^2-1)
                            +7v^-2 U-7v^-1+v).

Here is the derivation, including the cancellations rather than an assumed
twist eigenrelation. Put x=v^(2j+1), U=x+x^-1, a=[j]^2, b=[j+1]^2,
O=[2j+1]=(x-x^-1)/delta. Then

    a=(v^-1 x+v x^-1-2)/delta^2,
    b=(v x+v^-1 x^-1-2)/delta^2,
    a+b=beta*Lambda_j+1,     ab=Lambda_j^2,
    U=delta^2 Lambda_j+beta.

For alpha=2, the shift factors minus 1 are
delta*v^(2j+2)[2j+2] and -delta*v^(-2j)[2j]. Cancel those factors against
D_t's corresponding denominators. The remaining scalar is

    delta^2*v/(x-x^-1)*(x*b*(S-b)-x^-1*a*(S-a)).

Direct Laurent expansion gives

    (x*b-x^-1*a)/(x-x^-1)=(vU-2)/delta^2,
    (x*b^2-x^-1*a^2)/(x-x^-1)
      =(v^2 U^2-4vU+6-v^2-v^-2)/delta^4.

Substitute U=delta^2 X+beta and use v^2-1=v*delta to obtain T_2 above.

For alpha=-1, the shifts minus 1 are -(1+v^(-2j-2)) and -(1+v^(2j)).
Cancel their cosh factors against [2j+2]=[j+1](v^(j+1)+v^(-j-1)) and
[2j]=[j](v^j+v^-j). Put f=(x/v-1)/delta=v^j[j] and
g=(1-1/(vx))/delta=v^(-j-1)[j+1]. Then f+g=O/v and

    (g*b+f*a)/O=(v^-2 U+v-3v^-1)/delta^2
               =v^-2 X+v^-1.

The remaining scalar is -S/v+(g*b+f*a)/O, giving T_-1.

For alpha=-3 factor 1+y^3=(1+y)(1-y+y^2) in both shift terms. After
the same cosh cancellation, replace f by f*(1-x/v+x^2/v^2) and g by
g*(1-1/(vx)+1/(v^2 x^2)). Their sum divided by O is

    v^-3(U^2-1)-2v^-2 U+2v^-1.

Their a,b weighted sum divided by O is

    delta^-2*(v^-4(U^3-2U)-4v^-3(U^2-1)
                                     +7v^-2 U-7v^-1+v).

To check the last expansion explicitly, write y=x/v and z=1/(vx).
The f numerator is y^3-2y^2+2y-1, and the g numerator is
1-2z+2z^2-z^3. Multiplication by the corresponding squared quantum
integers gives

    (y^3-2y^2+2y-1)(y+y^-1-2)
      =y^4-4y^3+7y^2-7y+4-y^-1,
    (1-2z+2z^2-z^3)(z+z^-1-2)
      =-z^4+4z^3-7z^2+7z+z^-1-4.

Add these, divide by x-x^-1 and delta^2, and use
(x^2-x^-2)/(x-x^-1)=U,
(x^3-x^-3)/(x-x^-1)=U^2-1,
(x^4-x^-4)/(x-x^-1)=U^3-2U. This gives T_-3 as displayed.
At j=0 the backward coefficient is omitted; the canceled g/f formulas
remain valid because the corresponding [j] factor is zero. At j=t the
forward coefficient has [t-j]=0. Thus these identities retain both endpoints.

## M46. Exact source moment relations, including the two-edge cross term

For a one-edge twisted transform define the actual finite moment

    F_alpha(t,ell)=sum_{j=0}^t [2j+1]omega_alpha(j)E_t(j,ell).

Self-adjointness M43a applied to omega and the kernel, followed by M42 and
M45, proves the source relation

    sum_j [2j+1]omega_alpha(j)E_t(j,ell)
             *(Lambda_ell+T_alpha(Lambda_j;S))=0.        (M46a)

For alpha=-1, for example, this explicitly eliminates the first moment:

    sum_j [2j+1]omega_-1(j)Lambda_j E_t(j,ell)
      =(v*(S-1)-v^2 Lambda_ell)F_-1(t,ell).

For alpha=2 the corresponding relation eliminates a second moment; for
alpha=-3 it eliminates a third, since their leading polynomial coefficients
are nonzero. These are independently proved finite-source relations, not
the assumption that Delta=0. They must be applied with their exact weights;
multiplying M46a by an arbitrary j-dependent factor is not justified.

For a two-edge vertex, retain the exact product-rule cross term. Put

    Gamma(f,g)(j)=a_j(f(j+1)-f(j))(g(j+1)-g(j))
                    +c_j(f(j-1)-f(j))(g(j-1)-g(j)).

Finite distributivity gives D_t(fg)=f D_t g+g D_t f+Gamma(f,g). Thus with
f=E_t(.,ell), g=E_t(.,m), self-adjointness proves

    sum_j [2j+1]omega_alpha(j)
       *((Lambda_ell+Lambda_m+T_alpha(Lambda_j;S))
                                E_t(j,ell)E_t(j,m)
          -Gamma(E_t(.,ell),E_t(.,m))(j))=0.            (M46b)

This is the correct relation for the two middle vertices in the Jones source.
Omitting Gamma would incorrectly turn one-edge moment reduction into a
two-edge theorem. Source boundary weights and Gamma are explicit and safe
at both endpoints. Equations M46a/b supply new source identities with which
to reduce the bounded-degree shell moments and interior terms of Delta.
Their simultaneous combination with the actual fourteen comparison
coefficients, and the proof of complete cancellation, remain unfinished.

## M47. NEW HAND PROOF: arbitrary one-edge twist moments reduce finitely

M46a only treats the unweighted moment relation. One must not multiply it
by a j-dependent factor. Instead derive a NEW self-adjoint relation for
each polynomial weight, as follows. This closes arbitrary one-edge moments
for the endpoint twists rather than just the first two or three moments.

Work first with an independent x and write

    X=(x+x^-1-beta)/delta^2,
    X_plus=(v^2*x+v^-2*x^-1-beta)/delta^2,
    X_minus=(v^-2*x+v^2*x^-1-beta)/delta^2,
    a=(v^-1*x+v*x^-1-2)/delta^2,
    b=(v*x+v^-1*x^-1-2)/delta^2,
    O=(x-x^-1)/delta,
    O_plus=(v*x-v^-1*x^-1)/delta,
    O_minus=(v^-1*x-v*x^-1)/delta.

Thus X_plus-X=O_plus and X_minus-X=-O_minus. On the actual grid these
are Lambda_{j+1}, Lambda_{j-1}, [j]^2, [j+1]^2, [2j+1], [2j+2], [2j].
For alpha in {2,-1,-3} put sigma=(-1)^alpha and

    h_plus=sigma*v^alpha*x^alpha,
    h_minus=sigma*v^alpha*x^-alpha.

For m>=1, define the divided DIFFERENCE POLYNOMIALS, without rational poles,

    U_plus,m=sum_{h=0}^{m-1}X_plus^(m-1-h)*X^h,
    U_minus,m=sum_{h=0}^{m-1}X_minus^(m-1-h)*X^h.

For m=0 define both to be zero. Finite geometric factorization gives
X_plus^m-X^m=O_plus*U_plus,m and
X_minus^m-X^m=-O_minus*U_minus,m. Substitution into D_t from M42 yields

    D_t(omega_alpha(j)*Lambda_j^m)
      =omega_alpha(j) Q_alpha,m(Lambda_j;S),
    Q_alpha,m(X;S)=X^m*T_alpha(X;S)
       +(b(S-b)h_plus U_plus,m-a(S-a)h_minus U_minus,m)/O. (M47a)

Although the displayed construction uses x, it defines an ordinary polynomial
in X. Here is a proof, not a numerical observation. Its second numerator is
a Laurent polynomial in x. Under x -> x^-1, a and b swap, h_plus and
h_minus swap, X_plus and X_minus swap, and X is unchanged. Thus the numerator
changes sign. Any antisymmetric Laurent polynomial is a finite linear
combination of x^r-x^-r; each is divisible by x-x^-1. Each resulting quotient
is symmetric and is a polynomial in x+x^-1, by the recurrence

    (x^(r+1)-x^(-r-1))/(x-x^-1)
      =(x+x^-1)*(x^r-x^-r)/(x-x^-1)
          -(x^(r-1)-x^(-r+1))/(x-x^-1).

Since x+x^-1=delta^2 X+beta, M47a is polynomial in X. Its coefficients are
in Q(v,S); its construction introduces only nonzero scalar denominators,
not color-dependent evaluation poles. Its degree is at most m+abs(alpha):
the antisymmetric numerator's largest Laurent exponent is at most
m+abs(alpha)+1, and division by x-x^-1 lowers it by one. The first term has
the same bound from M45.

The leading coefficient is actually nonzero, so the degree is exactly
m+abs(alpha). To compute it, use the original difference expression before
splitting out T. As x has large positive exponent, its forward coefficient
b(S-b)/(O*O_plus) has leading constant -v/delta^2, and its backward
coefficient a(S-a)/(O_minus*O) has leading constant -1/(v*delta^2).
X has leading term x/delta^2, X_plus has v^2*x/delta^2, and X_minus has
v^-2*x/delta^2. For alpha=2 only the forward h_plus term contributes the
largest exponent. For alpha=-1 or -3 only the backward h_minus term does.
This computes the leading X coefficients

    Q_2,m:  -v^(3+2m)*delta^2,
    Q_-1,m:  v^(-2-2m),
    Q_-3,m:  v^(-4-2m)*delta^4.                        (M47b)

Each is nonzero in Q(v), for all m>=0. This calculation is comparison of
Laurent leading terms, not a real limit or an assumption about the sequence.
For m=0 it recovers the leading coefficients already shown in M45.
At j=0 the a=[j]^2 factor is zero and the canceled M47a is regular; the
omitted backward term is respected. At j=t the b(S-b) factor is zero and
the upper term vanishes. Thus the polynomial identity holds on the whole
finite grid, with both endpoint conditions derived rather than guessed.

Now let the actual one-edge moments be

    M_r=sum_{j=0}^t [2j+1]omega_alpha(j)Lambda_j^r E_t(j,ell).

Self-adjointness applied to omega_alpha*Lambda^m and E_t(.,ell) gives

    Lambda_ell*M_m + sum_{h=0}^{m+abs(alpha)} q_h(S)M_h=0,
    Q_alpha,m(X;S)=sum_h q_h(S)X^h.                    (M47c)

For r>=abs(alpha), take m=r-abs(alpha) and solve this INDEPENDENTLY PROVED
identity for its highest moment:

    M_r=-(Lambda_ell*M_m+sum_{h=0}^{r-1}q_h(S)M_h)/q_r(S).

The divisor q_r is one of the nonzero monomials in M47b, not a pivot whose
nonvanishing requires searching colors. Strong induction on r proves that
ALL moments lie in the span of M_0,...,M_(abs(alpha)-1). In particular the
positive endpoint twist needs at most two base moments and the negative
endpoint twist needs at most three, even for the degree-twelve shell weights.
This is an all-color symbolic source reduction with an explicit recurrence
for its POLYNOMIAL MOMENTS; it assumes no recurrence or vanishing of Jones
or Delta. It does not yet identify the full operator coefficients.

For a two-edge vertex the same derivation retains its exact extra term:

    sum_j [2j+1]omega_alpha(j) E_t(j,ell)E_t(j,m')
       *(Q_alpha,r(Lambda_j;S)+(Lambda_ell+Lambda_m')Lambda_j^r)
      =sum_j [2j+1]omega_alpha(j)Lambda_j^r
                         Gamma(E_t(.,ell),E_t(.,m'))(j).

The Gamma moments need their own reductions. The one-edge span bound must
not be used to declare those coupled moments absent. This is the remaining
middle-vertex obstruction to applying the endpoint reduction to the entire
Delta comparison.

## M48. Exact transcription audits of the new source identities

Small Fraction-arithmetic checks at v=2 and v=3/2 gave the following results:

* M42a: 182 cases with t<=5, every j,k<=t, including support creation and
  both boundary points.
* M45 twist polynomials: 90 cases, t<=4, every j<=t, all three distinct twists.
* M43 orthogonality/norm: 110 cases, t<=4, every pair ell,m<=t.
* M46a: 90 one-edge finite moment identities on that range.
* M46b: 330 two-edge identities, including their explicit Gamma cross term.

The initial audit wrote (-1)**(alpha*j) with a negative integer exponent;
Python converted this to a float, causing a spurious tiny nonzero sum. The
audit was corrected to use the exact parity sign (-1 if alpha*j is odd,
otherwise 1). All rerun checks used only exact Fraction operations and passed.
No Jones color was computed. These checks audit transcription and boundaries;
the arbitrary-color proofs are M41–M47's finite algebra and self-adjointness.

## M49. NEW HAND PROOF: cleared color shift for the upper kernel moments

For the upper kernel K_t(j), factorial cancellation proves on j<=t

    K_{t+1}(j)/K_t(j)
      =[t+1]^2/([t+1-j][t+j+2])
      =[t+1]^2/(Lambda_{t+1}-Lambda_j).

Use K_t(j)=0 for j>t to write the CLEARED identity on the whole new grid:

    (Lambda_{t+1}-Lambda_j)K_{t+1}(j)=[t+1]^2 K_t(j),
                       0<=j<=t+1.                    (M49a)

At j=t+1 both sides are zero, but K_{t+1}(t+1) itself is nonzero. Thus the
cleared law correctly retains the newly created upper term and must not be
divided there. For the actual endpoint moments

    M_h(t)=sum_{j=0}^t [2j+1]omega_alpha(j)K_t(j)Lambda_j^h,

multiply M49a by [2j+1]omega_alpha(j)Lambda_j^h and sum the full new grid.
The zero extension of K_t removes its last term on the right. This proves

    M_{h+1}(t+1)=lambda*M_h(t+1)-A*M_h(t),
    lambda=Lambda_{t+1}, A=[t+1]^2, h>=0.             (M49*)

This is an exact color link between the DEFINING sums, independent of any
guessed recurrence. It is particularly useful because M47 already eliminates
the high moments within each color.

## M50. NEW HAND PROOF: explicit finite color charts for endpoint transforms

Put d=abs(alpha), m=t+1, lambda=Lambda_m, A=[m]^2, S_new=[m+1]^2, and write

    T_alpha(X;S_new)=sum_{h=0}^d c_h X^h,
    D_alpha=lambda+T_alpha(lambda;S_new).

At the NEW color m, M46a uses the actual spectral endpoint ell=m. It gives
lambda*M_0(m)+sum_h c_h M_h(m)=0. Iterating the cleared link M49* gives

    M_h(m)=lambda^h M_0(m)
               -A*sum_{i=0}^{h-1}lambda^(h-1-i)M_i(t).

Substitute into that independently proved finite-source relation to obtain

    D_alpha*M_0(m)
      =A*sum_{i=0}^{d-1}
             (sum_{h=i+1}^d c_h lambda^(h-1-i)) M_i(t). (M50a)

We now prove the divisor nonzero, without assuming a pivot guard. Evaluate
the twist identity at j=m, the upper endpoint of its actual new-color grid.
Here a_m=0 and c_m=[m]^2/[2m]. Set z=v^m. Since [2m]=[m](z+z^-1),

    D_alpha=[m]*([m+1]
                   +(((-1)^alpha)*z^(-2alpha)-1)/(z+z^-1)).

For our three distinct twists this simplifies exactly to

    D_-1=v^-1[m]^2,
    D_2=[m]*(v[m]+z^-3),
    D_-3=[m]^2*(v^-1-delta*z^4).                      (M50b)

For alpha=-1 use (-(z^2)-1)/(z+z^-1)=-z and
[m+1]-z=v^-1[m]. For alpha=2 use
(z^-4-1)/(z+z^-1)=-z^-1+z^-3 and [m+1]=v[m]+z^-1.
For alpha=-3, factor z^6+1=(z^2+1)(z^4-z^2+1) and use
[m+1]-z=v^-1[m], z^2-1=delta*z*[m]. These give M50b with no endpoint pole.

m=t+1>=1, so [m] is nonzero. The alpha=2 factor v[m]+v^(-3m) is a Laurent
polynomial with strictly positive coefficients, since
[m]=v^(m-1)+v^(m-3)+...+v^(-m+1); it cannot vanish over Q(v).
For alpha=-3 the remaining factor is
v^-1-v^(4m+1)+v^(4m-1), whose unique highest exponent is 4m+1 with
coefficient -1. It too is nonzero. Thus every divisor in M50a is nonzero
at EVERY natural base color, rather than only after a numerical specialization.

Define the row entries

    r_i=A/D_alpha*sum_{h=i+1}^d c_h lambda^(h-1-i), i=0,...,d-1.

The actual d-component color chart has row zero r. For k=1,...,d-1 its
row is lambda^k*r minus the row with entries A*lambda^(k-1-i) for i<k
and zero otherwise. This follows directly from M49* and M50a. Its determinant
is A^d*c_d/D_alpha: subtract lambda times each previous original row from
row k to obtain -A*e_(k-1); expand the resulting determinant along the
last column. All three factors are nonzero by M45 and M50b.

This gives a two-component invertible color chart for alpha=2 and a
three-component one for alpha=-3. All entries are explicit rational functions
of v and z=v^(t+1), with established guards. The initial actual moments at
t=0 are M_0=1 and M_h=0 for h>0. The chart therefore propagates those
particular source transforms for every color. It is derived from their
finite sums; no unrelated certified recurrence is supplied as a hypothesis.

## M51. NEW HAND CLOSED EVALUATION: the negative single-crossing transform

For alpha=-1, d=1, c_1=v^-2 and D_-1=v^-1 A. Equation M50a therefore is

    M_0(t+1)=v^-1 M_0(t),   M_0(0)=1.

Induction yields the complete defining-sum identity

    sum_{j=0}^t [2j+1](-1)^j v^(-j(j+1))
                *(-1)^j[t]!^2/([t-j]![t+j+1]!)
      =v^-t.                                         (M51*)

Both signs shown are needed: one is the twist sign and the other is the
upper-kernel sign. This evaluates an actual one-edge negative-crossing
transform, independently of the operator Ahat. It can replace precisely
that transform where it occurs in the boundary and endpoint reductions.
It cannot replace the two-edge negative-middle vertex in the full source;
that vertex still has the explicit Gamma term from M46b.

## M52. Endpoint-chart transcription audit

Small exact Fraction checks at v=2 and v=3/2, for t=0,...,4, verified
150 cleared moment color links, 30 chart equations with their simplified
nonzero divisors, and 10 evaluations M51*. The audit obtained the cubic
coefficients of T_-3 by exact degree-three interpolation only to check the
transcription of M45; this is not a substitute for its polynomial derivation.
It computed no Jones colors. All tests passed.

## M53. NEW HAND PROOF: negative transform at every spectral label

Write F_alpha(t,l)=sum_(j=0..t) w_j*omega_alpha(j)*E_t(j,l), with
w_j=[2j+1]. This is a defining finite sum, not the Jones sequence F from M1.
Keep t fixed in this section, and put S=[t+1]^2.

Symmetry of E and M42 give the dual identity

    D_l E_t(j,l)=-Lambda_j E_t(j,l).

Consequently D_l F_-1(t,l)=-sum_j w_j*omega_-1(j)*Lambda_j*E_t(j,l).
M46a with T_-1 therefore proves

    D_l F_-1(t,l)=(v^2*Lambda_l+v*(1-S))*F_-1(t,l). (M53a)

Quantum integers, S, Lambda, and D are unchanged by v -> v^-1. Applying
this field involution to the already proved twist identity for omega_-1
gives, WITHOUT a new summation assumption,

    D_l omega_1(l)=(v^2*Lambda_l+v*(1-S))*omega_1(l).

At l=t, M51 gives F_-1(t,t)=v^-t. Define

    C_t=(-1)^t*v^(-t*(t+2)).

Then C_t*omega_1(t)=v^-t as well. The equation M53a uniquely determines a
solution on the entire finite grid from its value at the upper endpoint:
at l=t its a_t term vanishes, and c_t=[t]^2/[2t] is nonzero for t>=1;
at each successive l>=1, solve for the previous value using c_l, whose
quantum-integer factors all have positive indices. Thus descending induction
proves the equality at every l, with no division by a_t. When t=0 the
single defining term gives it directly. We have proved

    F_-1(t,l)=C_t*omega_1(l),  0<=l<=t.              (M53*)

This extends M51 from the upper spectral label to every actual label.

## M54. NEW HAND PROOF: collapse the entire negative middle crossing

The claim is the exact TWO-edge identity

    U_-1(t;l,m):=sum_(j=0..t) w_j*omega_-1(j)*E_t(j,l)*E_t(j,m)
       =C_t*omega_1(l)*omega_1(m)*E_t(l,m),
                         0<=l,m<=t.                (M54*)

It is not obtained by deleting M46b's Gamma term. We now prove it using a
second, independently derived identity for the actual finite edge kernel.

Let Omega(l)=omega_1(l), and conjugate the actual finite difference operator:

    Dtilde f(l)=Omega(l)^-1 * D_l(Omega*f)(l).

Use the Newton polynomials P_k from M41. The field involution v -> v^-1
applied to M47's alpha=-1 polynomial calculation gives a CANONICAL polynomial
expression for Dtilde applied to a degree-k polynomial, of degree at most k+1,
whose leading
coefficient for monic input is v^(2k+2). This uses the same regular endpoint
expression and scalar denominators as M47, so introduces no grid poles.
The degree assertion concerns this expression before grid evaluation; it
does not assert uniqueness of a polynomial representing a finite-grid function.
In particular a degree-(t+1) multiple of P_(t+1) vanishes on that grid.

For k>=1, Dtilde P_k vanishes at l=0,...,k-2: P_k and both of its existing
neighbor values vanish there. The distinct roots Lambda_0,...,Lambda_(k-2)
therefore imply divisibility by P_(k-1). Degree and leading coefficient give

    Dtilde P_k=A_k P_(k+1)+B_k P_k+C_k P_(k-1),
    A_k=v^(2k+2), C_k=-v^(2k)*b_k,
    b_k=[k]^2[t-k+1][t+k+1].                         (M54a)

To obtain C_k, evaluate at l=k-1. Only the forward neighbor is nonzero.
Relative to M42's support-creation calculation, its additional factor is
Omega(k)/Omega(k-1)=-v^(2k). The original value there is b_k P_(k-1).
For k=0 there is no lower term, and Dtilde P_0=v^2 P_1+v*(1-S)P_0.
The scalar B_k need not be expanded: it contributes symmetrically below.
At k=t the P_(t+1) term vanishes on the entire finite grid, as required.

The original source coefficients satisfy H_t(k+1)*b_(k+1)=-H_t(k). Hence

    H_t(k+1)*C_(k+1)=H_t(k)*A_k,  0<=k<t.          (M54b)

Apply Dtilde in each variable to the proved polynomial expansion
E_t(l,m)=sum_(k=0..t) H_t(k)*P_k(Lambda_l)*P_k(Lambda_m).
Every B_k term is symmetric. The neighboring-degree terms match by M54b;
the absent lower term and the zero P_(t+1) upper term retain both boundaries.
Therefore

    Dtilde_l E_t(l,m)=Dtilde_m E_t(l,m)             (M54c)

on the whole grid. In particular the proposed right side
V(l,m)=C_t*Omega(l)*Omega(m)*E_t(l,m) satisfies D_l V=D_m V.

The defining sum U_-1 satisfies D_l U_-1=D_m U_-1 as well: applying either
operator to its respective edge gives the identical factor -Lambda_j in
each summand. Its column at m=0 is F_-1(t,l)/[t+1], because E_t(j,0)=1/[t+1].
By M53*, this is precisely V(l,0).

Finally the commutation equation propagates a column forward in m. At
m=0 omit the nonexistent previous column; for m<t, the coefficient of
column m+1 is a_m, with positive-index numerator and denominator factors,
and is nonzero. Thus solve

    a_m U(l,m+1)=D_l U(l,m)+(a_m+c_m)U(l,m)-c_m U(l,m-1).

The same equation holds for V. Induction from their equal column zero proves
M54* for every column. For t=0 the defining sum is 1. This completes the
arbitrary-color hand proof with no recurrence for Jones and no assumed
target cancellation.

An exact Fraction transcription audit at v=2 and v=3/2 checked all 110
instances with t<=4 and l,m<=t against the defining double-edge sum. Every
case passed. The proof is the finite-grid argument above, not these samples.
Separate exact audits on t<=5 checked 42 all-label identities M53* and
182 conjugated-kernel commutation identities M54c, including both boundaries.
All passed; no Jones color was computed.

## M55. Apply the proved middle-crossing collapse to BOTH formulas

In M22's exact four-vertex source, the j2 vertex has twist -1 and its two
incident edges are E_t(j1,j2) and E_t(j2,j3). Its full range is 0,...,t.
Thus M54* performs its ENTIRE sum, including both endpoints. Multiplying
the new omega_1 factors by the original omega_2 weights gives omega_3,
since omega_a(j)*omega_b(j)=omega_(a+b)(j) including the parity signs.
With d_t=c_t*C_t=(-1)^t*v^(-3*t*(t+2))/[t+1], the independent source is

    S(t)=d_t * sum_(a,b,c=0..t)
          w_a*w_b*w_c*omega_3(a)*omega_3(b)*omega_-3(c)
                    *E_t(a,b)*E_t(b,c).             (M55a)

Equivalently, independently summing its two leaves gives

    S(t)=d_t * sum_(b=0..t) w_b*omega_3(b)
                           *F_3(t,b)*F_-3(t,b).     (M55b)

These are exact finite-sum regroupings, not a guessed Jones recurrence. The
F_3 and F_-3 symbols remain their independent defining edge transforms;
M55b does not assert they are already closed rational functions.

Denote the triple sum in M55a by T(t). Apply the proved source equality at
each of the fourteen colors in M30 separately. The user's precise comparison
is now

    L(n)=d_(s+13)*T(s+13),
    H(n)=-sum_(r=0..12) b_r(s)*d_(s+r)*T(s+r),
    Delta(n)=d_(s+13)*T(s+13)
                   +sum_(r=0..12) b_r(s)*d_(s+r)*T(s+r).

All b_r are evaluated at the SAME base s=n-13. Each T retains its OWN full
finite range. Performing the contraction before a shell partition is valid;
applying M54* to a truncated j2 shell separately would not be valid without
retaining its omitted terms. This reduction eliminates the coupled negative
middle vertex and one complete sum. The remaining positive-three middle
vertex, the positive/negative-three leaf transforms, and the actual fourteen
operator coefficients still require their complete cancellation. No equality
Delta=0 is claimed by this reduction alone.

## M56. The reduced source has two edges and three channel sums

Expand BOTH edge kernels in M55a by M41, then perform the three independent
finite vertex sums. The result is an exact two-edge channel formula

    S(t)=d_t sum_(k,h=0..t) H_t(k)*H_t(h)
                  *Z_3(t,k)*Z_3(t,k,h)*Z_-3(t,h),     (M56*)
    d_t=(-1)^t*v^(-3*t*(t+2))/[t+1].

The Z definitions are precisely those of M6, with incident label lists
(k), (k,h), and (h). Indeed P_k(Lambda_j)=[j+k]!rf(j-k), including its
zero support, so each expanded vertex sum is its stated Z. No extra factors
of [t+1] enter this regrouping. The original four-vertex source had three
edge sums and four vertex sums; this has two and three respectively.

Every term in the expanded five-index formula is explicitly

    d_t*H_t(k)*H_t(h)
       *t_3((k),a)*t_3((k,h),b)*t_-3((h),c),

on 0<=k,h,a,b,c<=t, with a>=k, b>=max(k,h), c>=h imposed by zero support.
This is the independent symbolic source, not a recurrence-defined sequence.
It is proper to use M56* at each of the fourteen colors in L-H, because
M54 performed a complete finite sum before this new domain decomposition.

## M57. Exact color shifts for the reduced comparison

For k,h<=s and r>=0, the color-dependent factor of M56* satisfies

    d_(s+r)*H_(s+r)(k)*H_(s+r)(h)
        =d_s*H_s(k)*H_s(h)*rho_r(s;k,h),

    rho_r=(-1)^r*v^(-3*r*(2*s+r+2))*[s+1]/[s+r+1]
       *product_(u=1..r)
           ([s+u-k]*[s+u-h]/([s+u+k+1]*[s+u+h+1])). (M57a)

This follows by dividing the positive-index factorial expressions:
d_(s+r)/d_s has exactly the displayed sign, v power and quantum-integer
ratio; each H ratio is product [s+u-k]/[s+u+k+1]. All divided indices
are positive. Empty products give rho_0=1. No vertex label occurs in rho.

For each of the three vertices i, let alpha_i=(3,3,-3),
I_i=((k),(k,h),(h)), z_i=Z_(alpha_i)(s,I_i), and
tau_i=t_(alpha_i)(I_i,s+1). For common edge labels k,h<=s, tau_i is nonzero:
every factorial and inverse-factorial index is supported and [2s+3] is nonzero.
The source summand's exact vertex shift ratio is

    eta_alpha(I,j)=t_alpha(I,j+1)/t_alpha(I,j)
      =(-1)^alpha*v^(2*alpha*(j+1))*[2j+3]/[2j+1]
                         *product_(k in I) [j+k+1]/[j+1-k].

Only j>=s+1 is used below, so every divided index is positive. Define the
explicit SHORT scalar sums

    beta_(i,r)=sum_(u=0..r-1)
                     product_(p=0..u-1) eta_(alpha_i)(I_i,s+1+p),
    beta_(i,0)=0.

They have at most thirteen terms for this operator. Finite splitting gives

    Z_(alpha_i)(s+r,I_i)=z_i+tau_i*beta_(i,r).       (M57b)

No large symbolic sum is being claimed zero by these shift rules. They put
the largest-color and every lower-color formula into the SAME actual source
states, with only short rational products left in their coefficients.

## M58. Eight exact common-domain states for L-H

For epsilon in {0,1}^3 put

    Xtilde_epsilon=product_(i=1..3)
                         (tau_i if epsilon_i=1, otherwise z_i),
    Wtilde_s(k,h)=d_s*H_s(k)*H_s(h).

M57, finite distributivity, and b_13=1 give the exact common-square
contribution to the user's comparison:

    sum_(k,h=0..s) Wtilde_s(k,h)
                    *sum_epsilon Ctilde_epsilon(s;k,h)*Xtilde_epsilon,

    Ctilde_epsilon=
       rho_13*product_(i:epsilon_i=1) beta_(i,13)
       +sum_(r=0..12) b_r(s)*rho_r
                              *product_(i:epsilon_i=1) beta_(i,r). (M58*)

The empty beta product is 1. Thus the r=0 term contributes b_0 only to
epsilon=000, because beta_(i,0)=0 on every selected tau factor. The signs
are plus in the difference L-H, and all b_r retain the SAME base s. The
rho factors must not be replaced with M14's former three-edge ratio.

This is an exact reduction from sixteen to eight common interior states.
It does NOT imply the eight scalar coefficients vanish individually; the
actual finite source relations and their boundary contributions must still
cancel the full expression. The raw operator is unchanged.

## M59. Two complete outer regions, with short supported channels

At color t=s+r, split the edge-label square disjointly as

    common: 0<=k,h<=s,
    region 1: s<k<=t, 0<=h<=t,
    region 2: 0<=k<=s, s<h<=t.

Let Vtilde_i(s,r) be the sum of the ACTUAL M56* summand over region i,
including d_t. Define both Vtilde_i(s,0)=0. The complete difference, including
all domains of both formulas, is now exactly

    Delta(n)=sum_(k,h=0..s) Wtilde_s(k,h)
                            *sum_epsilon Ctilde_epsilon*Xtilde_epsilon
       +Vtilde_1(s,13)+Vtilde_2(s,13)
       +sum_(r=1..12) b_r(s)*(Vtilde_1(s,r)+Vtilde_2(s,r)). (M59*)

In region 1, Z_3(t,k) and Z_3(t,k,h) start at k and max(k,h), respectively,
and therefore have at most r<=13 supported terms each. The remaining
Z_-3(t,h) keeps its full defining range. In region 2, Z_3(t,k,h) and
Z_-3(t,h) likewise have at most thirteen terms, while Z_3(t,k) keeps its
full range. No zero H_s outside its support was divided out. Their actual
H_t factors have supported factorial indices and must be used directly.

For reference, the short two-incident channel is explicitly

    Z_alpha(t,k,h)=sum_(j=max(k,h)..t)
         omega_alpha(j)*[2j+1]
                *[j+k]!*[j+h]!/([j-k]!*[j-h]!),

and the analogous one-incident sum has just its respective single factorial
ratio. Thus M59* leaves eight common interior states and two boundary regions,
with two short channels on each boundary term. Both original formulas are
covered at every s>=0. The remaining obligation is the complete cancellation
of THIS explicit expression using the actual raw coefficients, not a sample
test or a separately assumed Jones recurrence.

Small exact Fraction audits at v=2 and v=3/2, with s,r=0,...,3 and every
k,h<=s, checked 240 identities M57a and 720 vertex-shift identities M57b
against their direct factorial products and finite vertex sums. All passed,
including r=0. No Jones color or total operator residual was evaluated.
The all-index derivation remains the finite regrouping and product algebra
above. A complete arbitrary-index cancellation certificate is still needed.

## M60. NEW HAND TELESCOPING: both remaining leaf channels

For epsilon in {1,-1}, alpha=3*epsilon, and natural k,j, define the actual
primitive

    Pi_epsilon(k,j)=(-1)^j*v^(3*epsilon*j^2)
                                *[j+k]!*rf(j-k-1).

Here rf is the global zero extension from M4. Its value at j=0 is zero,
including k=0. The claim is the GLOBAL summand identity

    Pi(k,j+1)-Pi(k,j)=t_(3epsilon)((k),j)*R_epsilon(k,Lambda_j),
    R_epsilon(k,X)=-v^(epsilon*(k+2))*(delta^2*X+beta)
                                      +v^(epsilon*(1-k)). (M60a)

For epsilon=1 use the factorial successor and rf_prev, without dividing
by [j-k]. Factoring omega_3(j)*[j+k]!*rf(j-k) leaves

    -v^(3j+3)*[j+k+1]-v^(-3j)*[j-k].

Set x=v^(2j+1). Expansion of the two quantum integers gives this as

    -v^(k+2)*(x^2-x^-2)/delta
                             +v^(1-k)*(x-x^-1)/delta
      =[2j+1]*(-v^(k+2)*(x+x^-1)+v^(1-k)).

Since x+x^-1=delta^2*Lambda_j+beta, this is M60a. Applying v -> v^-1
proves epsilon=-1, because quantum integers and Lambda are fixed by that
involution. The proof using rf_prev covers j<k, j=k and the support edge
without division. In particular neither a sampled identity nor a recurrence
for the Jones source is assumed.

Finite telescoping over j=0,...,t yields the endpoint

    B_epsilon(t,k)=Pi_epsilon(k,t+1)
      =(-1)^(t+1)*v^(3*epsilon*(t+1)^2)
                                      *[t+k+1]!*rf(t-k).

Use the GLOBAL Newton identity
P_(k+1)(Lambda_j)=(Lambda_j-Lambda_k)*P_k(Lambda_j). Therefore the first
Lambda moment of the one-incident channel is
Z_(3epsilon)(t,k+1)+Lambda_k*Z_(3epsilon)(t,k). Substituting into M60a and
using delta^2*Lambda_k=v^(2k+1)+v^(-2k-1)-beta gives the exact local relation

    delta^2*Z_(3epsilon)(t,k+1)
         +v^(epsilon*(2k+1))*Z_(3epsilon)(t,k)
       =-v^(-epsilon*(k+2))*B_epsilon(t,k).          (M60*)

This holds for ALL natural t,k, including k=t and k>t. For k>t both
channels and the endpoint are zero. At k=t, Z(t,t+1)=0 but B(t,t) is NONZERO;
it must not be discarded. The equation then gives exactly the direct upper
value (-1)^t*v^(3*epsilon*t*(t+1))*[2t+1]!. This supplies a concrete leaf
source relation with its required boundary contribution.

## M61. Explicit closed finite-factorial expression for every leaf

M60* can be solved backwards from the actual supported value Z(t,t+1)=0.
All divided coefficients are powers of v, and hence nonzero over Q(v):

    Z(t,k)=-delta^2*v^(-epsilon*(2k+1))*Z(t,k+1)
                                  -v^(-3*epsilon*(k+1))*B_epsilon(t,k).

Iterating this exact relation, not a guessed recurrence, proves

    Z_(3epsilon)(t,k)=(-1)^t sum_(m=k..t)
       (-delta^2)^(m-k)
       *v^(epsilon*(3*t*(t+2)-m*(m+3)+k^2))
                                      *[t+m+1]!/[t-m]!,  k<=t. (M61*)

The product of backward coefficients before the m-th endpoint is
(-delta^2)^(m-k)*v^(-epsilon*(m^2-k^2)); multiplication by the explicit
-v^(-3epsilon*(m+1))*B(t,m) gives exactly the displayed sign and exponent.
All factorial indices are nonnegative. For k>t the empty sum and the defining
channel are both zero. Thus this is a fully evaluated leaf formula with
only factorials, Laurent monomials, and a single finite sum remaining.
It is a proved alternate expression for the independent source ingredients,
not a definition of Jones through the operator Ahat.

Exact Fraction audits at v=2 and v=3/2 checked196 global primitives for
j,k<=6,132 local channel relations for t<=5 (including unsupported k),
and132 closed leaf expressions. All passed. No Jones colors were computed.

## M62. NEW HAND REDUCTION: the positive middle channel linearizes into leaves

The incident-label factors are the ordinary Newton polynomials P_k(X).
For K=max(k,h) and H=min(k,h), their product has the exact expansion

    P_K(X)*P_H(X)=sum_(r=0..H) c_(K,H,r)*P_(K+r)(X). (M62a)

There is a denominator-free, explicit finite recurrence for these coefficients:

    c_(K,0,0)=1,
    c_(K,l+1,r)=(Lambda_(K+r)-Lambda_l)*c_(K,l,r)
                                         +c_(K,l,r-1),

with c_(K,l,r)=0 outside 0<=r<=l. To prove it, multiply the l-th expansion
by X-Lambda_l and use
(X-Lambda_l)P_(K+r)=P_(K+r+1)+(Lambda_(K+r)-Lambda_l)P_(K+r).
Finite induction reaches l=H. Its quantum coefficient can be written

    Lambda_(K+r)-Lambda_l=[K+r+l+1]*[K+r-l].

In every nonzero term at a step l<H, K>=H>l, so those indices are positive.
In particular this construction has no color poles, no division and no
unverified linear solve. The top coefficient is1. Its constant coefficient
is P_H(Lambda_K)=[K+H]!/[K-H]!, a useful endpoint check.

Multiply M62a by omega_3(j)*[2j+1] and sum j=0,...,t. M41's GLOBAL support
identity identifies the actual middle channel with these polynomial factors.
We have proved

    Z_3(t,k,h)=sum_(r=0..H) c_(K,H,r)*Z_3(t,K+r).    (M62*)

For supported k,h<=t, terms K+r>t are zero, so the sum can stop at
min(H,t-K). If K>t the defining channel and every leaf on the right are
zero. Substitution of M61* yields a wholly explicit factorial expression
for the middle channel as well. It is not the incorrect two-edge reduction
obtained by dropping Gamma: this proof is ordinary polynomial linearization
before the finite sum, followed by the genuine leaf identity M60*.
An exact Fraction audit at v=2 and v=3/2, t<=4, checked450 Newton-product
equalities on the finite grid,110 middle-channel linearizations and110
affine middle-channel expressions from M63 below. All passed. This computes
channel identities only; no Jones color or operator residual was computed.

## M63. Two scalar channel values suffice to express the reduced source

For fixed t define the two separately specified base sums

    z_plus(t)=Z_3(t,0), z_minus(t)=Z_-3(t,0).

Define a_(epsilon,k)=-v^(epsilon*(2k+1))/delta^2 and
b_(epsilon,t,k)=-v^(-epsilon*(k+2))*B_epsilon(t,k)/delta^2.
The forward version of M60* gives an exact AFFINE expression

    Z_(3epsilon)(t,k)=A_(epsilon,k)*z_epsilon(t)+e_(epsilon,t,k),
    A_(epsilon,k)=(-1)^k*v^(epsilon*k^2)/delta^(2k),
    e_(epsilon,t,0)=0,
    e_(epsilon,t,k+1)=a_(epsilon,k)*e_(epsilon,t,k)+b_(epsilon,t,k).

All coefficients are explicit finite factorial/Laurent expressions; no
unknown channel sum occurs in e. M62* gives a corresponding affine form
for the actual positive middle channel:

    Z_3(t,k,h)=M_(t,k,h)*z_plus(t)+g_(t,k,h),
    M=sum_(r=0..min(H,t-K)) c_(K,H,r)*A_(1,K+r),
    g=sum_(r=0..min(H,t-K)) c_(K,H,r)*e_(1,t,K+r),

for k,h<=t. These coefficients may depend on t,k,h and keep their full
finite sums; no rationality in v^t is asserted without evaluating them.

Substitute these three affine forms into M56*. For coefficient variables U,V,
define the explicit polynomial

    C_t(U,V)=d_t sum_(k,h=0..t) H_t(k)*H_t(h)
       *(A_(1,k)*U+e_(1,t,k))*(M_(t,k,h)*U+g_(t,k,h))
                                   *(A_(-1,h)*V+e_(-1,t,h)). (M63a)

It has degree at most2 in U and at most1 in V. Finite distributivity proves

    S(t)=C_t(z_plus(t),z_minus(t)).                  (M63*)

Thus the three channels can all be removed from the coefficient expressions:
only TWO scalar base sums remain. The six polynomial coefficients of C_t
still contain actual finite factorial sums. Their mere explicitness does not
prove their cancellation against the stored operator.

## M64. Apply the affine source reduction to the precise formula comparison

The two base sums have direct finite color tails because their incident
label is0 and P_0=1:

    z_epsilon(s+r)=z_epsilon(s)+theta_(epsilon,r)(s),
    theta_(epsilon,r)(s)=sum_(j=s+1..s+r)
                             (-1)^j*v^(3epsilon*j*(j+1))*[2j+1].

Each tail has at most13 terms for this operator and is explicit. Therefore
define the degree-(2,1) polynomial with actual finite-sum coefficients

    D_s(U,V)=C_(s+13)(U+theta_(1,13),V+theta_(-1,13))
       +sum_(r=0..12) b_r(s)*C_(s+r)(U+theta_(1,r),V+theta_(-1,r)).

The user's target is EXACTLY

    L(n)-H(n)=D_s(z_plus(s),z_minus(s)), s=n-13.     (M64*)

Every original color domain is inside its actual C_(s+r); there are no lost
outer regions or truncated-channel substitutions. All operator coefficients
are still evaluated at the fixed s. This is an alternative to the eight-state
and two-region expression M59*, derived by evaluating its source channels
before doing color comparison.

Proving all six coefficients of D_s zero would be a SUFFICIENT all-index
proof of the target, but is not asserted here and is not necessary without
an independence theorem for the two base sums. They are actual Laurent
polynomials, not independent formal indeterminates. If coefficients remain,
their evaluation at the actual base sums must still be canceled by a proved
identity. Do not infer a completed annihilation proof merely from the
degree bound or replace the remaining finite factorial sums with guessed
rational coefficient functions.

## M65. NEW HAND EVALUATION: closed Newton linearization coefficients

For K>=H>=0 and 0<=r<=H, the denominator-free coefficients of M62 have
the closed factorial expression

    c_(K,H,r)=[H]!* [K+H]!* [K]!
                 /([r]![H-r]![K+r]![K-H+r]!).        (M65*)

All factorial indices are nonnegative. This formula is proved by the M62
recurrence, not fitted from samples. At H=0 it is1. The r=0 recurrence
multiplies by [K+H+1][K-H], giving precisely the factorial formula at H+1.
The top r=H+1 coefficient is1 from the previous top coefficient. For
1<=r<=H, divide by the nonzero proposed c_(K,H,r). The two ratios are

    c_(K,H+1,r)/c_(K,H,r)
      =[H+1][K+H+1][K-H+r]/[H+1-r],
    c_(K,H,r-1)/c_(K,H,r)
      =[r][K+r][K-H+r]/[H+1-r].

The recurrence follows from the scalar product identity

    [H+1-r][K+H+r+1]+[r][K+r]=[H+1][K+H+1].

In general this identity is [a-b][c+b]+[b][c-a+b]=[a][c]; substitute the
quantum-integer definition and expand to verify it. Here a=H+1,c=K+H+1.
Multiplication by [K-H+r]/[H+1-r] establishes the required recurrence.
The induction step is used only for H<K, so the divisions above are safe.
This proves the arbitrary-index formula. An exact Fraction transcription
audit at v=2 and v=3/2 checked168 coefficients for K<=6; all agreed with
the independent denominator-free recurrence.

Write m=K+r. The same coefficient has the symmetric form

    c(k,h;m)=[k]![h]![k+h]!
              /([m-k]![m-h]![k+h-m]![m]!),
                   max(k,h)<=m<=k+h.                 (M65b)

Thus the actual positive middle channel is a single sum over m of this
explicit coefficient times Z_3(t,m), truncated at m<=t by genuine support.
There is no longer a hidden Newton-coefficient recurrence in that expression.

## M66. Triangular source with three leaves and no middle channel

Substitute M65b into M56* and cancel its [k]![h]! against the H_t factors.
For max(k,h)<=m<=min(k+h,t), define the supported coefficient

    K_t(k,h,m)=(-1)^(k+h)*[t-k]![t-h]![k+h]!
      /([k]![h]![t+k+1]![t+h+1]!
                           *[m-k]![m-h]![k+h-m]![m]!).

Finite regrouping gives the exact independent source

    S(t)=d_t sum_(m=0..t) sum_(k=0..m) sum_(h=m-k..m)
                     K_t(k,h,m)*Z_3(t,k)*Z_3(t,m)*Z_-3(t,h). (M66*)

Every channel in this expression is ONE-incident and has the proved simple
source relation M60*. The triangular inequalities ensure k,h<=m<=t, hence
every factorial denominator is supported. No zero-supported term was
divided out to obtain the formula.

One can instead use the nonnegative triangular coordinates a=m-k,
b=m-h,c=k+h-m: k=b+c,h=a+c,m=a+b+c and a+b+c<=t. In these coordinates
the coefficient is explicitly

    (-1)^(a+b)*[t-b-c]![t-a-c]![a+b+2c]!
      /([b+c]![a+c]![t+b+c+1]![t+a+c+1]!
                                      *[a]![b]![c]![a+b+c]!).

This removes all max/min operations from the triangular coefficient when
nonnegative coordinates are useful. It does not evaluate the total sum.

## M67. The triangular comparison has only one moving outer region

For each source color t=s+r, its triangle separates disjointly into m<=s
and s<m<=s+r; in the first part k,h<=m already imply k,h<=s. For common
labels the color ratio d_(s+r)K_(s+r)/d_s K_s is EXACTLY rho_r(s;k,h)
of M57a, because the additional linearization coefficient is independent of
color. There is no m-dependent extra factor to insert in rho.

Use the three one-incident channels with labels (k,m,h), twists (3,3,-3),
their actual z_i=Z_(alpha_i)(s,label_i), and their supported tau_i and
short beta_(i,r) from M57b. The coefficient Ctilde_epsilon of M58 has the
same FORM, now with beta evaluated at these three leaf labels. Define

    Wtriangle_s=d_s*K_s(k,h,m),
    Xtriangle_epsilon=product_i (tau_i if epsilon_i=1, else z_i).

The exact common-domain difference is

    sum_(m=0..s) sum_(k=0..m) sum_(h=m-k..m)
           Wtriangle_s*sum_epsilon Ctriangle_epsilon*Xtriangle_epsilon.

Let Vtriangle(s,r) be the ACTUAL color-(s+r) summand of M66*, including
d_(s+r), summed over s<m<=s+r and its full triangular k,h ranges. Set
Vtriangle(s,0)=0. The complete user's comparison is

    Delta(n)=common_triangle
          +Vtriangle(s,13)+sum_(r=1..12) b_r(s)*Vtriangle(s,r). (M67*)

All b_r still have the fixed base s=n-13. The outer m region has at most13
layers. There the Z_3(s+r,m) leaf has at most13 supported terms. The other
two leaves may keep long ranges; no claim is made that all three are short.
This is ONE moving outer region rather than M59's two regions. It arises
from performing the full middle-channel linearization before splitting the
color domains, so retains every boundary term of both formulas.

## M68. Explicit local shift factors of the triangular coefficient

For a supported triangular point at which BOTH the old and shifted terms
exist, positive-index factorial cancellation gives

    K_t(k+1,h,m)/K_t(k,h,m)
      =-[k+h+1][m-k]
           /([t-k][k+1][t+k+2][k+h-m+1]),
    K_t(k,h+1,m)/K_t(k,h,m)
      =-[k+h+1][m-h]
           /([t-h][h+1][t+h+2][k+h-m+1]),
    K_t(k,h,m+1)/K_t(k,h,m)
      =[k+h-m]/([m+1][m-k+1][m-h+1]).                (M68a)

The first shift requires k<m, the second h<m, and the third m<min(k+h,t).
These conditions imply every displayed denominator index is positive.
They must not be extrapolated as divided identities through absent triangle
points; new or removed facets require the actual zero extension or explicit
finite boundary values.

For completeness, the simultaneous color shift of this coefficient is

    K_(t+1)(k,h,m)/K_t(k,h,m)
          =[t+1-k][t+1-h]/([t+k+2][t+h+2])

on the old triangle. Multiplying by d_(t+1)/d_t gives rho_1, as required.
Each leaf obeys M60* along ITS respective index. Consequently the source
has three explicit factorial shift factors and three explicitly proved
inhomogeneous first-order leaf relations. A certificate can combine these
actual relations to cancel the eight common source states and the single
outer region. This specifies the concrete local algebra needed for that
remaining proof; it does NOT claim such a combination has already been
found for the fourteen stored operator coefficients.

## M69. NEW HAND ELIMINATION: homogeneous second-order leaf identities

The actual endpoint from M60 satisfies a simple GLOBAL label shift:

    B_epsilon(t,k+1)=[t+k+2][t-k]*B_epsilon(t,k).    (M69a)

This follows by the numerator factorial successor and the zero-extended
rf_prev identity in its denominator. At k=t the right side is zero and the
new B is zero; for k>t both B terms are zero. No division by [t-k] is needed.

Apply M60* at k and k+1, multiply its k equation by
v^-epsilon*[t+k+2][t-k], and subtract to eliminate the actual endpoint.
For Z_k=Z_(3epsilon)(t,k), T_k=[t+k+2][t-k], this proves

    delta^2 Z_(k+2)
       +(v^(epsilon*(2k+3))-v^-epsilon*T_k*delta^2) Z_(k+1)
                              -v^(2epsilon*k)*T_k Z_k=0. (M69*)

This is a genuine homogeneous recurrence DERIVED for the defining leaf
sums, valid for every natural t,k. Its leading coefficient delta^2 is
nonzero over Q(v). It includes k=t and unsupported indices without a
singularity. It is not an assumed recurrence for the target Jones residual.

## M70. Explicit two-component actual-source connections

It is more convenient to retain the actual endpoint than to use Z_(k+1)
as the second component. Define the column

    y_epsilon(t,k)=(Z_(3epsilon)(t,k),B_epsilon(t,k))^T.

M60* and M69a prove its label connection, on every natural k:

    y_epsilon(t,k+1)=S_epsilon(t,k)*y_epsilon(t,k),
    S_epsilon=[[ -v^(epsilon*(2k+1))/delta^2,
                                 -v^(-epsilon*(k+2))/delta^2 ],
               [ 0, [t+k+2][t-k] ]].               (M70a)

There is no label-dependent denominator. This actual-source matrix is
singular at k=t; invertibility there is neither needed nor asserted. The
relation sends the true endpoint vector to (0,0), respecting both supported
zeros at k=t+1.

For the color connection fix k<=t. The new vertex term is

    Z_(3epsilon)(t+1,k)-Z_(3epsilon)(t,k)
        =v^(3epsilon*(t+1))*[2t+3]/[t+1-k]*B_epsilon(t,k).

This follows by dividing its supported factorial expression by B(t,k).
The endpoint factorial shift independently gives

    B_epsilon(t+1,k)/B_epsilon(t,k)
       =-v^(3epsilon*(2t+3))*[t+k+2]/[t+1-k].

Thus on the OLD supported domain the exact color matrix is

    y_epsilon(t+1,k)=C_epsilon(t,k)*y_epsilon(t,k),
    C_epsilon=[[1, v^(3epsilon*(t+1))*[2t+3]/[t+1-k]],
               [0,-v^(3epsilon*(2t+3))*[t+k+2]/[t+1-k]]]. (M70b)

Its divisor [t+1-k] is nonzero because k<=t. The new label k=t+1 is NOT
in that old domain: both old source components vanish there, while the new
ones do not. This birth must be evaluated directly or by M61, never by
specializing a pole times the zero old vector.

Both label and color charts are rational functions of v,v^t,v^k. Their
finite iterates therefore give explicit eight-coordinate source transport
for the actual comparison. This is a smaller source frame than the original
sixteen-coordinate coupled-channel frame, with all its scalar source
relations already proved informally.

## M71. Simplex shifts avoid intermediate zero-over-zero transports

Use M66's nonnegative coordinates (a,b,c), with k=b+c,h=a+c,m=a+b+c.
Let Ksimplex_t(a,b,c)=K_t(k,h,m). At m<t, the three direct coefficient
ratios are, with these k,h,m,

    R_a=Ksimplex_t(a+1,b,c)/Ksimplex_t(a,b,c)
        =-[k+h+1]
             /([t-h][h+1][t+h+2][a+1][m+1]),
    R_b=Ksimplex_t(a,b+1,c)/Ksimplex_t(a,b,c)
        =-[k+h+1]
             /([t-k][k+1][t+k+2][b+1][m+1]),
    R_c=Ksimplex_t(a,b,c+1)/Ksimplex_t(a,b,c)
        =[k+h+1][k+h+2]
          /([t-k][t-h][k+1][h+1][t+k+2][t+h+2][c+1][m+1]). (M71a)

They follow directly from the factorial formula, rather than by composing
M68 ratios through an unsupported intermediate point. For example at b=0,
the individual h shift leaves the triangle; its apparent zero then cancels
a pole in a subsequent m shift. The direct R_a has neither that zero nor
that pole. Every displayed divisor is positive-index on m<t, including all
lower simplex facets a=0,b=0,c=0.

For an explicit ACTUAL eight-coordinate source column, in tensor order
(k,m,h), set

    f_t(a,b,c)=d_t*Ksimplex_t(a,b,c)
                  *y_1(t,k) tensor y_1(t,m) tensor y_-1(t,h).

Its 000 coordinate is the exact M66 source summand. Since an a shift
increments h,m; a b shift increments k,m; and a c shift increments all
three labels, M70 proves the following interior matrix transports:

    f(a+1,b,c)=R_a*(I tensor S_1(t,m) tensor S_-1(t,h))*f(a,b,c),
    f(a,b+1,c)=R_b*(S_1(t,k) tensor S_1(t,m) tensor I)*f(a,b,c),
    f(a,b,c+1)=R_c*(S_1(t,k) tensor S_1(t,m) tensor S_-1(t,h))*f(a,b,c).

There is no newly supplied source recurrence hypothesis: these matrices are
products of actual defining-sum identities. At color t+1 on the old simplex,
the color transport is rho_1(t;k,h) times
C_1(t,k) tensor C_1(t,m) tensor C_-1(t,h). All its divisors are positive
on the old simplex, including its upper facet m=t. New outer layers remain
the exact births accounted for in M67*.

## M72. Actual upper facet and finite simplex divergence

At m=t the middle leaf and endpoint satisfy

    Z_(3epsilon)(t,t)=-v^(-3epsilon*(t+1))*B_epsilon(t,t)
       =(-1)^t*v^(3epsilon*t*(t+1))*[2t+1]!,

by M60* and the supported zero at t+1. Cancellation of [t-k]! and [t-h]!
in K gives its actual upper coefficient

    K_t(k,h,t)=(-1)^(k+h)*[k+h]!
       /([k]![h]![t+k+1]![t+h+1]![k+h-t]![t]!).

Hence the combined d_t*Z_3(t,t) is
v^(-3t)*[2t+1]!/[t+1]. This supplies an explicit upper-facet source value
for every k,h with k+h>=t. At a=0 the k leaf is saturated too; at b=0
the h leaf is saturated too; their common corner has all three labels=t.
Use these actual values if a rational flux needs a regularized boundary.

For any genuinely defined flux functions F_a,F_b,F_c on the needed points,
let D_t={(a,b,c):a,b,c>=0,a+b+c<=t}. Finite reindexing proves, for each i,

    sum_(x in D_t) (F_i(x+e_i)-F_i(x))
      =sum_(x: sum(x)=t+1,x_i>=1) F_i(x)
                         -sum_(x in D_t:x_i=0) F_i(x). (M72*)

To see this, the shifted domain has x_i>=1 and sum(x)<=t+1; its overlap
with D_t cancels exactly. What remains is its upper facet and the omitted
lower facet. This covers t=0 as well. Summing the three identities is the
full simplex divergence formula.

For rational row fluxes against f, the finite functions and their actual
upper values must first be defined, with pole cancellation carried out
before boundary specialization. Do not infer an upper flux is zero merely
because the extended leaf vector at m=t+1 is zero: a row coefficient may
have a pole there. The preceding explicit facet values support that
calculation but do not supply a missing flux certificate. The final goal
still requires a concrete identity canceling the stored fourteen coefficients
through these transports, lower facets and moving outer layers.

Transcription audits for M65–M73 used exact Fractions at v=2 and v=3/2.
They checked350 triangular local coefficient shifts and252 color shifts;
132 homogeneous leaf relations and132 label charts (including support
zeros),84 color charts,420 direct simplex coefficient ratios,18 finite
simplex divergences,60 full leaf matrix commutations,720 label-transport
coordinates and560 color-transport coordinates of the ACTUAL eight-component
source frame, and40 upper-facet evaluations. All passed. These are source
and scalar identities, not verification of Jones colors or of the raw target.

## M73. NEW HAND COEFFICIENT IDENTITY: leaf color and label charts commute

The ACTUAL leaf source identities imply commutation on source vectors, but
we also need equality of the rational matrices themselves for reliable
coefficient reduction. For k<t, direct multiplication proves

    S_epsilon(t+1,k)*C_epsilon(t,k)
                    =C_epsilon(t,k+1)*S_epsilon(t,k). (M73*)

Here are its complete coefficient checks. The top-left entry agrees because
the label diagonal -v^(epsilon*(2k+1))/delta^2 is independent of color;
the lower-left entries are zero. For the lower-right entry, both sides are

    -v^(3epsilon*(2t+3))*[t+k+3][t+k+2].

For the upper-right entry, substitute M70's displayed coefficients, multiply
by the common nonzero delta^2*[t+1-k], then by v^(epsilon*(k+2)). The
remaining equality is, with A=t+k+2, B=t+1-k and A+B=2t+3,

    v^(3epsilon*(A+B))*[A]-v^(3epsilon*A)*[A+B]+[B]
       =delta^2*v^(epsilon*(2A+B))*[A][B][A+B].      (M73a)

For epsilon=1 set x=v^A,y=v^B and multiply by delta. The left side expands to

    x^4*y^3-x^2*y^3-x^4*y+x^2/y+y-1/y.

The right side is
x^2*y*(x-x^-1)*(y-y^-1)*(xy-x^-1*y^-1), which expands to the same Laurent
polynomial. The involution v -> v^-1 proves epsilon=-1. This completes all
four matrix entries over characteristic zero, without testing a specialization
or assuming the two actual source components are independent. Both required
divisors [t+1-k] and [t-k] are positive-index under k<t.

For the simplex source, different label charts act on different tensor
factors or apply successive shifts of the same chart, so their order agrees.
Each scalar transport is an actual quotient of the same Ksimplex coefficients;
the two-path scalar products telescope to the same quotient when both paths
are inside the simplex. M73 handles the color/label part. Thus the explicit
eight-coordinate matrix transports have exact interior compatibility, not
just compatibility after acting on selected numerical source vectors.
This removes a possible hidden extra-source-relation obligation from this
new frame. It still does not construct the rational flux rows or cancel the
stored operator's target row.

## M74. NEW HAND SOURCE RELATIONS: canonical primitives with regular endpoints

The simplex frame admits explicit source primitives rather than an assumed
recurrence or an unspecified boundary limit. Write a coordinate bit vector
sigma=(sigma_k,sigma_m,sigma_h) in the tensor order (k,m,h). Let e_sigma be
its coordinate row. For each direction i=a,b,c, with x_i that simplex label,
define the current primitive coefficient

    P_(i,sigma)(x)=[x_i]*[t+1-k]^(1-sigma_k)*[t+1-h]^(1-sigma_h)
                                               /[t+1-m]^sigma_m. (M74a)

This is defined at EVERY old-simplex point: m<=t makes its only possible
divisor positive-index. It vanishes on its own lower facet x_i=0.

For a label ell and twist epsilon define the regular two-component ROWS

    U_(epsilon,0)(t,ell)=(-v^(epsilon*(2ell+1))/delta^2,
                                        -v^(-epsilon*(ell+2))/delta^2),
    U_(epsilon,1)(t,ell)=(0,[t+ell+2]).

The first is exactly the top row of S_epsilon. The second is its bottom
row with the factor [t-ell] canceled BEFORE endpoint specialization.
Let e_0=(1,0),e_1=(0,1). The shifted primitive times the ACTUAL interior
transport has the following completely canceled row H_(i,sigma):

    H_(a,sigma)=-[k+h+1]*[t+1-k]^(1-sigma_k)
                     /([h+1][t+h+2][m+1])
          *(e_(sigma_k) tensor U_(1,sigma_m)(t,m)
                                      tensor U_(-1,sigma_h)(t,h)),

    H_(b,sigma)=-[k+h+1]*[t+1-h]^(1-sigma_h)
                     /([k+1][t+k+2][m+1])
          *(U_(1,sigma_k)(t,k) tensor U_(1,sigma_m)(t,m)
                                                   tensor e_(sigma_h)),

    H_(c,sigma)=[k+h+1][k+h+2]
              /([k+1][h+1][t+k+2][t+h+2][m+1])
          *(U_(1,sigma_k)(t,k) tensor U_(1,sigma_m)(t,m)
                                      tensor U_(-1,sigma_h)(t,h)). (M74b)

For m<t, these are literal rational row identities
H_(i,sigma)(x)=P_(i,sigma)(x+e_i)*e_sigma*M_i(x), where M_i is M71's
actual simplex matrix. Here is the full cancellation mechanism. The a
direction increments h,m, so its scalar R_a contains1/[t-h]. If sigma_h=0,
the shifted P numerator supplies [t-h]; if sigma_h=1, the bottom row of S_h
supplies it. The b direction does the same for k. The c direction cancels
both k,h factors in this way. Whenever sigma_m=1, the shifted P divisor
[t-m] cancels the bottom-row factor of S_m. Its remaining row is U_(1,1).
The shifted [x_i+1] cancels the corresponding factorial ratio in every
direction. Those are ALL canceled factors; M74b lists the remaining ones.

Every remaining denominator in M74b has positive index on the ENTIRE old
simplex, including m=t and every corner. Thus the rows have actual finite
upper values; there is no unproved pole guard or substitution of zero times
an infinity. These are24 explicit canonical primitive rows, eight per axis.

## M75. NEW HAND FINITE PROOF: twelve zero-upper and twelve upper families

Let g(x) be any Laurent-polynomial profile in v^a,v^b,v^c with coefficients
defined at the fixed color t. In particular it is defined on the old simplex
and its next upper facet. Define the finite flux on old points by

    F_(i,sigma)(x)=g(x)*P_(i,sigma)(x)*e_sigma*f_t(x).

On its next upper points x+e_i with m=t, define its value by the EXPLICIT
canceled row

    F_(i,sigma)(x+e_i)=g(x+e_i)*H_(i,sigma)(x)*f_t(x).

Each next upper point has a unique predecessor in the chosen direction.
Interior transport M71 and coefficient cancellation M74 give the finite
difference identity everywhere on the old simplex, including its top facet:

    F(x+e_i)-F(x)
       =(g(x+e_i)*H_(i,sigma)(x)
                         -g(x)*P_(i,sigma)(x)*e_sigma)*f_t(x).

The lower flux vanishes because P contains[x_i]. Apply the actual finite
simplex divergence M72 to prove, with NO target-vanishing assumption,

    sum_(x in D_t) (g(x+e_i)*H_(i,sigma)(x)
                     -g(x)*P_(i,sigma)(x)*e_sigma)*f_t(x)
       =sum_(x in D_t:m=t) g(x+e_i)*H_(i,sigma)(x)*f_t(x). (M75*)

If sigma_m=0, the middle row of H is the top row of S_1(t,t). M60 proves
that it annihilates the ACTUAL endpoint vector y_1(t,t), since its next
Z value is zero. All other factors are regular, so the upper contraction
is zero. There are therefore TWELVE unconditional zero-upper source
families: three directions times the four (sigma_k,sigma_h) choices.

If sigma_m=1, its canceled middle row is (0,[2t+2]). It has generally
nonzero upper contraction and must be retained. These are the other
TWELVE families. Their exact upper formulas are M76 below. The distinction
comes from explicit row cancellation and the independently proved supported
leaf identity, not a claim that all upper source vectors vanish.

This proves actual finite source relations for arbitrary profiles g with
the stated guards. It does not assume g solves any coefficient matching
problem. The profiles needed to cancel the fourteen stored coefficients
are still unknown; these are proved ingredients for that remaining proof.

## M76. NEW HAND EVALUATION: the twelve nonzero primitive upper contractions

On m=t, the actual middle B component simplifies together with the Jones
source prefactor to a particularly short expression:

    d_t*B_1(t,t)=-v^3*[2t+1]!/[t+1].              (M76a)

Indeed the two signs multiply to-1 and the exponent is
-3t(t+2)+3(t+1)^2=3. No color-dependent quadratic exponent survives.
Multiplying by the canceled middle row [2t+2] gives

    -v^3*(v^(t+1)+v^(-t-1))*[2t+1]!,

using [2t+2]=[t+1]*(v^(t+1)+v^(-t-1)).

For sigma_m=1, write L_(i,sigma) for the scalar prefactor in the respective
H row M74b evaluated at m=t. Define its remaining two-leaf contraction

    G_(a,sigma)=(e_(sigma_k)*y_1(t,k))
                            *(U_(-1,sigma_h)(t,h)*y_-1(t,h)),
    G_(b,sigma)=(U_(1,sigma_k)(t,k)*y_1(t,k))
                                           *(e_(sigma_h)*y_-1(t,h)),
    G_(c,sigma)=(U_(1,sigma_k)(t,k)*y_1(t,k))
                            *(U_(-1,sigma_h)(t,h)*y_-1(t,h)).

Then the complete actual upper contraction is

    H_(i,sigma)*f_t(x)
      =-v^3*(v^(t+1)+v^(-t-1))*[2t+1]!
                       *K_t(k,h,t)*L_(i,sigma)*G_(i,sigma). (M76*)

The coefficient K_t(k,h,t) is the explicit positive-index factorial ratio
from M72, including its sign. All remaining denominators of L are positive.
Each G factor is either a leaf, its B endpoint, its actual next leaf when
the bit is0, or [t+ell+2]*B when the bit is1. This formula includes all
upper corners. If ell=t the next leaf is zero, but the bit-one regularized
B contraction need not be zero. The surviving corner contribution therefore
is explicitly preserved by M76*, not discarded through a naive matrix
specialization. Substitution into M75 gives twelve fully evaluated boundary
source relations in characteristic zero.

These twelve are families in the NEW triangular source frame. Their count
does not certify the original twelve terminal target balances in the older
1319-coordinate frame. The stored operator coefficients still have to be
matched to actual profiles and the full moving-color outer terms.

Exact Fraction audits at v=2 and v=3/2, for t<=3, independently checked
5760 coefficient coordinates of the interior canonical row identities,
192 complete finite primitive balances with the nonconstant profile
g(a,b,c)=1+v^(a+2b-c)+v^(-a+b+2c),480 zero-upper contractions and480
explicit nonzero-family upper formulas. All passed, including t=0 and
the full set of upper corners. The finite balances compare actual local
primitive contractions to their derived facets; no Jones color or raw
operator action was evaluated. Arbitrary-index proofs are M74–M76's
coefficient cancellation, actual-source transport and finite reindexing.

## M77. Exact fourteen-color readout in the new actual source frame

For a supported old label ell<=s, the finite iterate of M70b is explicitly

    y_epsilon(s+r,ell)=[[1,Gamma_(epsilon,r)(s,ell)],
                           [0,D_(epsilon,r)(s,ell)]]*y_epsilon(s,ell),

    D_(epsilon,r)=(-1)^r*v^(3epsilon*r*(2s+r+2))
                       *product_(u=1..r) [s+ell+u+1]/[s-ell+u],

    Gamma_(epsilon,r)=sum_(u=1..r)
       (-1)^(u-1)*v^(3epsilon*((2u-1)*s+u^2+u-1))*[2s+2u+1]
          *product_(p=2..u)[s+ell+p]/product_(p=1..u)[s-ell+p]. (M77a)

For r=0 the matrix is the identity. The D formula follows by dividing the
two explicit B endpoints. The u-th Gamma term is the ratio of the ACTUAL
new vertex term at j=s+u to B_epsilon(s,ell): its sign, exponent and
factorial successor products give exactly M77a. Thus neither formula
assumes a source recurrence beyond the defining finite-sum identity. Every
divisor is positive-index under ell<=s and u>=1.

In tensor order (k,m,h), define the row entries for all eight bits sigma:

    R_sigma(s;k,h,m)=rho_13(s;k,h)
                      *product_(j:sigma_j=1) Gamma_(epsilon_j,13)(s,ell_j)
       +sum_(r=0..12) b_r(s)*rho_r(s;k,h)
                      *product_(j:sigma_j=1) Gamma_(epsilon_j,r)(s,ell_j),
    (ell_1,ell_2,ell_3)=(k,m,h), (epsilon_1,epsilon_2,epsilon_3)=(1,1,-1).

An empty selected product is1, so the zero-color term is b_0 only in
coordinate000. This is the completely explicit rational coefficient row for
the common-domain formula comparison against the ACTUAL f_s from M71:

    Delta(n)=sum_(x in D_s) R(s;x)*f_s(x)
               +Vtriangle(s,13)+sum_(r=1..12) b_r(s)*Vtriangle(s,r). (M77*)

No channel sums remain inside R. Its entries are rational functions of
v,v^s,v^a,v^b,v^c (equivalently the three label units), with at most13 terms
per Gamma and the unchanged stored coefficient values b_r(s). The actual
source and all color-domain births remain in f and Vtriangle. The raw
coefficient table is still the immutable one in M1.

This identifies the exact missing coefficient task. One possible proof
certificate would give profiles g_(i,tau) such that all EIGHT coordinates
of the explicit row R equal a finite sum of the primitive rows from M75.
The common-domain sum would then equal the corresponding explicit M76
upper contractions, which must cancel Vtriangle's actual moving layers.
No profiles or row-span membership are supplied or assumed here. Both the
coefficient identity and that final boundary cancellation remain proof
obligations, rather than new hypotheses claiming the target already vanishes.

## M78. Cancel spurious label denominators in the target coefficients

M77a initially writes each Gamma with a product of [s-ell+p] divisors.
For the k and h leaves they cancel against rho_r's numerator BEFORE any
coefficient matching. This is a useful exact simplification of the raw target.

Let gamma_(epsilon,u)(s,k) denote the u-th term in Gamma_(epsilon,r).
The k-factor of rho_r is product_(p=1..r)[s-k+p]/[s+k+p+1]. Its product
with that term has factorial part exactly

    product_(p=u+1..r)[s-k+p]
                                  /product_(p=u+1..r+1)[s+k+p]. (M78a)

Its scalar term is still
(-1)^(u-1)*v^(3epsilon*((2u-1)*s+u^2+u-1))*[2s+2u+1]. At u=r the
numerator is empty and the denominator is the single [s+k+r+1]. The
h cancellation is identical, with epsilon=-1. If both bits are selected,
apply the two independent cancellations term by term. This proves that the
target row need not carry any [s-k+p] or [s-h+p] denominators at all.

The middle Gamma has no corresponding rho numerator, so its possible
divisors are genuinely product_(p=1..u)[s-m+p], 1<=u<=13. The first
[s+1-m] matches the canonical middle-B primitive divisor in M74. Products
with p>=2 are nonzero both on the old simplex and on its next upper facet:
there m<=s+1 implies s-m+p>=p-1>=1. Consequently profile denominators of
that future-factor form have explicit guards and introduce no new upper
specialization pole. Future factors [s+k+p],[s+h+p] with p>=2 are positive
as well. The color-only factors and a_13 guard remain those already proved.

This cancellation is an all-index factorial-product identity, not an
experiment or an inferred degree bound. It narrows the genuine source pole
inventory of the eight target coefficients and identifies where the already
proved regularized upper primitives are needed. It does not by itself solve
the rational profile matching or prove Delta=0.

Exact Fraction checks at v=2 and v=3/2, s<=2, all supported old leaf labels,
both twists, and EVERY r=0,...,13 checked336 color-readout identities and
336 B color iterates against the defining vertex sums and explicit endpoints.
Another2184 checks verified the target denominator cancellation term by term.
All passed. These verify only the scalar/source conversions, not a raw
operator action or Jones color. A fresh streaming SHA256 check still gives
519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41 for the
immutable raw operator input.

## M79. Descent of the leaf connections to the actual Q-index units

To avoid unnecessary square-root index units in coefficient arithmetic,
rescale the endpoint component to beta_epsilon(t,k)=v^(-epsilon*k)*B_epsilon(t,k).
Let q=v^-2, Q_t=q^t and Q_k=q^k. This uses the user's convention that Q
acts on the indexing set by multiplication by q to that index. Rescaling
the ACTUAL source column introduces no guessed identity.

Its label matrix is

    Sbeta=[[ -v^epsilon*Q_k^-epsilon/delta^2, -v^(-2epsilon)/delta^2 ],
           [ 0, v^-epsilon*T ]],
    T=Q_t^-1*(1-q^2*Q_t*Q_k)*(1-Q_t/Q_k)/(1-q)^2.

The color matrix is upper triangular with diagonal (1,d) and upper entry c:

    c=v^(3epsilon+2)*Q_t^(-(3epsilon+1)/2)*Q_k^(-(epsilon+1)/2)
                           *(1-q^3*Q_t^2)/(1-q*Q_t/Q_k),
    d=-v^(9epsilon+1)*Q_t^(-3epsilon)*Q_k^-1
                           *(1-q^2*Q_t*Q_k)/(1-q*Q_t/Q_k).

Both displayed half-integer-looking exponents are INTEGERS for epsilon=+/-1:
(3epsilon+1)/2 is2 or-1, and (epsilon+1)/2 is1 or0. The matrices therefore
are rational in the actual q-index units, with v only in scalar constants.
Their derivation is literal gauge transformation of M70: the label
off-diagonal becomes constant, and the color off-diagonal is multiplied
by v^(epsilon*k). Substituting
[n]=v^(n-1)*(1-q^n)/(1-q) gives exactly the coefficients above.
All previous positive-index guards persist. This does not prove an operator
identity; it removes an avoidable coefficient-field enlargement from the
remaining exact certificate matching.
An exact Fraction transcription audit checked all three displayed coefficients
in40 cases at v=2 and v=3/2, both twists, t<=3 and every old supported label.
All passed. This is a source gauge check, not an annihilation check.

## M80. New-agent review: what is established and what has not been checked

Review begins2026-10-05 after the user resumes the one-hour task and requests
review as its first step. The reviewed path is M1–M5, M36–M43, M47,
M53–M56, M60–M79 and their named source dependencies. No new Lean build or
Jones-color verification is part of this review.

The source normalization agrees with the inspected Lean definitions:
NewtonSource811.edgeWeight and labelFactor give exactly H and P from M5;
TwistedSource811.scale and vertexWeight give its framing scalar and twists;
ChannelNetwork811.jones_channel_source identifies that finite source with
the braid-defined sequence at every natural index without an AnnAll premise.
A811StoredBraidAction explicitly binds q=v^-2, the n+r offsets and reversible
coefficient clearing. These inspected theorem statements and bodies do not
assume annihilation or sampled residual zeros. This is source inspection,
not a fresh transitive axiom audit or a recompiled kernel receipt.

The review found no fatal error in the inspected source transformations.
The negative-crossing collapse M54 is supported by an actual finite-grid
operator argument, not by the numerical audits. Its polynomial-degree
statement has been clarified to refer to the canonical polynomial expression
before grid evaluation. M43's eigenvalue-separation argument is repaired to
use the exact product [ell+m+1][ell-m]; the former highest-term wording
did not explicitly cover the zero polynomial Lambda_0.

M63's word "independent" has been replaced with "separately specified."
No independence of z_plus and z_minus was proved. M64 remains an equality
after evaluation at their ACTUAL values. Its six coefficients contain
color-dependent finite sums of unbounded length; the degree-(2,1) statement
does not turn the task into six fixed polynomial checks or a finite-window
annihilation theorem. The existing sufficiency/necessity warning is essential.

M74–M76 are genuine finite source identities. Their upper flux is defined
by an explicitly canceled row, and the finite difference at the top facet
uses that definition; the remaining upper contraction is then independently
evaluated. This does not assume a source outside its supported domain.
The twelve zero-upper contractions use the actual leaf's supported zero,
while the other twelve retain the canceled B contribution at the corners.
Their count has no implication that the older twelve operator-specific
terminal balances are complete.

The decisive missing work is unchanged: no concrete profiles have been
shown to reproduce the eight entries of the stored operator target R, and
no full upper/moving-color cancellation has been proved. Generic local
source relations do not establish membership of this particular target in
their span. A successful decomposition must be uniform in the symbolic
color and verified against all eight rational coefficients, not solved or
sampled separately at selected colors. No conclusion Ann(Ahat,S) follows
from the number of sections, small tests, matrix compatibility, or source
rank alone. The raw operator remains unmodified.

## M81. Review improvement: shorter proof of the negative first column

M53's closed transform can be proved directly from the existing finite
identities M23 and M24. This removes M43 and the moment/color-chart chain
M45–M51 from the FIRST-COLUMN proof needed by M54.

For 0<=ell<=t, expand M41's actual edge kernel and exchange the finite sums:

    F_-1(t,ell)=sum_(k=0..t) H_t(k)*P_k(Lambda_ell)*Z_-1(t,k),

where Z_-1(t,k) is the one-incident channel. It equals the two-incident
Z_-1(t,k,0) because P_0=1. Terms k>ell vanish by the actual Newton support.
M23's proved negative primitive gives, for k<=ell<=t,

    H_t(k)*Z_-1(t,k)=C_t*(-1)^k*v^k/[k]!^2,
    C_t=(-1)^t*v^(-t*(t+2)).

Consequently

    F_-1(t,ell)=C_t*sum_(k=0..ell)
                   (-1)^k*v^k*[ell+k]!/([k]!^2[ell-k]!)
                =C_t*(-1)^ell*v^(ell*(ell+1)),      (M81*)

where the last equality is precisely M24's closed q-binomial sum.
All support and denominator guards are k<=ell<=t and those already proved
in M23–M24. The actual Lean sources inspected for these two ingredients are
NegativeFace811.source_closed and LowerQBinomial811.closed_sum. No additional
recurrence or induction hypothesis about Jones is introduced.

The rest of M54 still needs M42's edge eigenidentity and the conjugated
Newton polynomial action. M47's alpha=-1 polynomial calculation supplies
that action through v inversion, but its general higher-moment conclusions
and the endpoint color charts are unnecessary for this proof path. The
shortened dependency chain should be used for eventual formalization rather
than re-formalizing every exploratory lemma in the manual.

## M82. Put the ACTUAL target coefficients in the q-index field

For M82 onward use N=q^s, K=q^k, H=q^h, M=q^m, with q=v^-2.
These are scalar index units, not the earlier auxiliary N=v^s. H here is
a scalar argument, distinguished from the forward formula H(n).
Rescale each endpoint to Btilde_epsilon(s,ell)=v^(epsilon*(1-ell))*B_epsilon(s,ell).
The actual leaf vector is ytilde=(Z_(3epsilon),Btilde_epsilon). The eight
weighted states ftilde are M71's f with these three endpoint replacements.
Coordinate000, and hence the independent Jones source, is unchanged.

Conjugating M70b by this diagonal gauge gives the following color matrices,
where L=q^ell and N=q^s:

    Ctilde_+(N,L)=[[1, q^-2*N^-2*(1-q^3*N^2)/(L-q*N)],
                   [0,-q^-5*N^-3*(1-q^2*N*L)/(L-q*N)]],
    Ctilde_-(N,L)=[[1, N*L*(1-q^3*N^2)/(L-q*N)],
                   [0,-q^4*N^3*(1-q^2*N*L)/(L-q*N)]].       (M82a)

This follows by [j]=v^(j-1)*(1-q^j)/(1-q) in each entry of M70b.
Its upper-right entry is the old one multiplied by v^(epsilon*(ell-1));
the lower-right entry is unchanged. Thus all entries are in Q(q,N,L).

The first row of the r-fold color transport is (1,phi_(epsilon,r)(L)).
Set phi_(epsilon,0)=0. Multiplying the triangular matrices gives

    phi_(+,r)(L)=sum_(u=1..r)
       (-1)^(u-1)*q^((4-3*u^2-5*u)/2)*N^(1-3*u)
       *(1-q^(2*u+1)*N^2)*product_(j=2..u)(1-q^j*N*L)
       /product_(p=1..u)(L-q^p*N),

    phi_(-,r)(L)=sum_(u=1..r)
       (-1)^(u-1)*q^((3*u^2+u-4)/2)*N^(3*u-2)*L
       *(1-q^(2*u+1)*N^2)*product_(j=2..u)(1-q^j*N*L)
       /product_(p=1..u)(L-q^p*N).                         (M82b)

For the u-th term multiply the first u-1 lower-right entries, evaluated
at N,qN,...,q^(u-2)N, by the upper-right entry at q^(u-1)N. Collecting
powers gives exactly the displayed exponents, which are integers. This is
an explicit multiplication, not a new source hypothesis.

The scalar color ratio from M57/M77 becomes

    rho_r=(-1)^r*q^(3*r*(r+3)/2)*N^(3*r)
       *(1-q*N)/(1-q^(r+1)*N)
       *product_(p=1..r)((K-q^p*N)*(H-q^p*N))
       /product_(p=2..r+1)((1-q^p*N*K)*(1-q^p*N*H)).        (M82c)

At r=0 this is1. It follows either from M57's factorial products or by
multiplying rho_1 at N,qN,...,q^(r-1)N; the (1-qN) factors telescope.

For alpha,beta in {0,1}, with a selected product interpreted as1 for bit0,
define the ACTUAL coefficient functions

    A_(alpha,beta)=sum_(r=0..13) b_r*rho_r
                         *phi_(+,r)(K)^alpha*phi_(-,r)(H)^beta,
    F_(alpha,beta)(M)=sum_(r=1..13) b_r*rho_r
                 *phi_(+,r)(K)^alpha*phi_(-,r)(H)^beta*phi_(+,r)(M).

Here b_13=1 and all b_r are the unchanged stored values at s, as in M30.
These are exactly Rtilde_(alpha,0,beta) and Rtilde_(alpha,1,beta), because
Rtilde_sigma=R_sigma*product_(selected labels ell) v^(epsilon*(ell-1)).
Thus A is independent of M, while each F is a PROPER rational function of
M with only simple possible poles P_p=q^p*N, p=1,...,13. The plus phi
has numerator degree u-1 and denominator degree u in each term. This
property is established for the actual target, not a proposed ansatz.

## M83. Exact middle-index pole removal, with its upper flux

Fix supported k,h<=s and sum m from l=max(k,h) to U=min(k+h,s).
For every coordinate (alpha,1,beta), its two outside leaf components are
constant in m. M68 and the Btilde label shift give its scalar transport

    ftilde_(alpha,1,beta)(m+1)=lambda(M)*ftilde_(alpha,1,beta)(m),
    lambda(M)=q*M^2/(N*K*H)
       *(1-K*H/M)*(1-q^2*N*M)*(1-N/M)
       /((1-q*M)*(1-q*M/K)*(1-q*M/H)).                    (M83a)

This is asserted on the interior l<=m<U. Its derivation multiplies
[k+h-m]/([m+1][m-k+1][m-h+1]) by
v^-1*[s+m+2][s-m]. Their v powers and (1-q) powers give M83a.
All denominator indices on this range, and at m=U, are positive.

For p>=1, set P=q^p*N, D=(P-K)*(P-H), and take any coefficient r
independent of M. Define

    w_p(M)=-r*(M-K)*(M-H)/((M-P)*D),
    delta(w_p)(M)=lambda(M)*w_p(q*M)-w_p(M).

After cancellation, the shifted term is

    lambda(M)*w_p(q*M)
      =-r*q*(M-K*H)*(1-q^2*N*M)*(M-N)
                    /(N*(1-q*M)*(q*M-P)*D).             (M83b)

The canceled factors are (qM-K)(qM-H), against the two corresponding
denominators of lambda. The residue of delta(w_p) at M=P is r.
For p>=2 its only other future pole is P/q, whose residue is
-lambda(P/q)*r/q. These statements follow by multiplying by M-P or
M-P/q and substituting, and use only rational coefficient evaluations.
They do not evaluate the actual sequence outside its support.

The current flux w_p(M)*ftilde(m) is zero at m=l, since M equals K or H.
For p>=2 its shifted flux is also zero at m=U: M83b has a factor
M-KH when U=k+h and a factor M-N when U=s. No denominator vanishes there.
Consequently finite reindexing proves sum_m delta(w_p)(M)*ftilde(m)=0.

For p=1 cancel qM-P=q*(M-N) FIRST in M83b. Its regular upper value at
m=s is

    h(r)=-r*(N-K*H)*(1+q*N)/(N*(q*N-K)*(q*N-H)).         (M83c)

Thus its finite sum is h(r)*ftilde(s) when k+h>=s, and zero otherwise.
If k+h=s the factor N-KH makes that boundary zero too. All lower facets
remain zero. The upper flux here is DEFINED by the canceled expression;
it is not obtained by multiplying an infinite coefficient by a zero source.
This also proves the statement at s=k=h=0. The factors P-K and P-H are
nonzero on k,h<=s because p>=1, and 1-qM is nonzero for every m>=0.

## M84. Apply pole removal to ALL FOUR actual middle-endpoint coefficients

Let F be any one of the four proper functions in M82. Its initial residues
r_p^(0) are explicit: in phi_(+,r), the u-th term contributes at P_p, p<=u,

    (-1)^(u-1)*q^((4-3*u^2-5*u)/2)*N^(1-3*u)
    *(1-q^(2*u+1)*N^2)*product_(j=2..u)(1-q^(j+p)*N^2)
    /product_(j=1..u,j!=p)(q^p*N-q^j*N).                 (M84a)

Multiply by the corresponding b_r*rho_r*outside phi factors and sum
r>=u>=p. No coefficient of the raw operator is changed by this formula.

Starting at p=13 and descending to2, let r_p be the current residue,
subtract delta(w_p), and update the next residue by

    r_(p-1) <- r_(p-1) + lambda(q^(p-1)*N)*r_p/q.       (M84b)

Finally use r_1 for the p=1 primitive. This is a fixed finite arithmetic
algorithm for the ACTUAL coefficients, not a search for unknown profiles.
Set D_p=(P_p-K)*(P_p-H), S=sum_p r_p/D_p and
T=sum_p r_p/((1-P_p)*D_p). After these subtractions the remainder is

    S*Psi(M)+T*Chi(M),
    Psi(M)=(q-1)*M-(1/(q*N)+q*(K*H+N)-1-K-H),
    Chi(M)=(q^-1-K*H)*(1-q*N)^2/(N*(1-q*M)).          (M84c)

Proof: the remaining rational function has only a possible simple pole
at M=q^-1 and polynomial part of degree at most1. The original F is
proper. The polynomial part of delta(w_p) is
r_p*((1-q)*M+1/(qN)+q*(KH+N)-1-K-H)/D_p.
Its (1-qM)^-1 coefficient is
-r_p*(q^-1-KH)*(1-qN)^2/(N*(1-P_p)*D_p).
Subtracting these gives M84c. With all other poles removed, equality of
these polynomial parts and residues proves the rational identity.

There is a further exact zero-boundary primitive

    w_0(M)=(M-K)*(M-H)/M,
    delta(w_0)=Psi+Chi.                               (M84d)

Substitute M83a to verify it; the apparent pole at M=0 cancels. Its
current lower flux vanishes, and its shifted expression has the factors
(M-KH)(M-N), so its upper flux vanishes as well. M never vanishes on the
actual grid. Therefore, with

    zeta=T-S=sum_(p=1..13) r_p*P_p/((1-P_p)*D_p),

the actual finite middle sum satisfies

    sum_m F(M)*ftilde_(alpha,1,beta)(m)
      =zeta*sum_m Chi(M)*ftilde_(alpha,1,beta)(m)
         +h(r_1)*ftilde_(alpha,1,beta)(s),             (M84*)

where the last term is included only for k+h>=s. All r_p, zeta and h
are explicitly determined from the stored b_r by M84a–b. This is already
a proved reduction of half the ACTUAL target coordinates; it does not
assert that the remaining coordinates or boundary sum cancel.

## M85. NEW HAND EVALUATION: the remaining middle moment is a closed product

First evaluate an untwisted channel directly. For k,h<=s, define

    V(j)=[j+k+1]![j+h+1]!*rf(j-k)*rf(j-h)/[k+h+1].

The elementary quantum-integer identity

    [j+k+1][j+h+1]-[j-k][j-h]=[2j+1][k+h+1]

follows by substituting [a]=(v^a-v^-a)/(v-v^-1) and canceling its four
Laurent products. Factorial successors and rf_prev now give

    V(j)-V(j-1)=[2j+1]*P_k(Lambda_j)*P_h(Lambda_j).

Use the actual supported lower endpoint: V(max(k,h)-1)=0. When k=h=0
the initial j=0 term is1 and V(-1) is defined as0, so no negative numerator
factorial is used. All earlier summands vanish by support. Finite telescoping
therefore proves

    Z_0(s,k,h)=[s+k+1]![s+h+1]!
                      /([s-k]![s-h]![k+h+1]).          (M85a)

Taking h=0 gives
Z_0(s,m)=[s+1]*[s+m+1]!/([s-m]![m+1]) on m<=s, and zero beyond.
Apply the already proved Newton product linearization M65 inside this
UNTWISTED finite sum. Since K_s(k,h,m)=H_s(k)*H_s(h)*c(k,h;m), it yields

    sum_(m=max(k,h)..min(k+h,s)) K_s(k,h,m)
                  *[s+m+1]!/([s-m]![m+1])
       =(-1)^(k+h)/([s+1][k+h+1][k]!^2[h]!^2).       (M85b)

This proof needs only the one-line primitive above and finite reordering;
no external hypergeometric summation theorem or guessed recurrence is used.

By its explicit definition,

    Btilde_+(s,m)/(1-q^(m+1))
      =(-1)^(s+1)*v^(3*(s+1)^2+1)/(1-q)
                       *[s+m+1]!/([s-m]![m+1]).

Multiply M85b by this scalar, by d_s, and by Chi's numerator. Substitute
q^-1-KH=q^-1*(1-q)*v^(-k-h)*[k+h+1] and
[s+1]=v^s*(1-qN)/(1-q). Every color-dependent factor cancels, giving

    d_s*sum_m K_s(k,h,m)*Btilde_+(s,m)*Chi(q^m)
      =(-1)^(k+h+1)*v^(6-k-h)*(1-q)^2/([k]!^2[h]!^2). (M85*)

All denominators above have positive quantum-integer indices. This is an
all-index hand proof of the exact middle moment left by M84, including
k=0, h=0, k=s, h=s and s=0; it is not inferred from finite-color checks.

## M86. The resulting explicit two-label formula for the target difference

Write u_alpha(k)=ytilde_+(s,k)_alpha and z_beta(h)=ytilde_-(s,h)_beta.
Let W(k,h)=(-1)^(k+h+1)*v^(6-k-h)*(1-q)^2/([k]!^2[h]!^2).
For each alpha,beta obtain zeta_(alpha,beta) and r_(alpha,beta,1) from
the ACTUAL F_(alpha,beta) by M84a–b. M84–M85 replace its entire middle
sum by zeta*W*u_alpha*z_beta plus its explicit upper term.

For middle bit0, A_(alpha,beta) is independent of m. Reversing only the
proved Newton linearization gives sum_m K_s*Z_3(s,m)=
H_s(k)*H_s(h)*Z_3(s,k,h). Thus the complete common-domain difference is

    sum_(k,h=0..s) sum_(alpha,beta in {0,1}) u_alpha(k)*z_beta(h)
       *(d_s*H_s(k)*H_s(h)*A_(alpha,beta)*Z_3(s,k,h)
                                      +zeta_(alpha,beta)*W(k,h))
    +sum_(0<=k,h<=s, k+h>=s) sum_(alpha,beta)
       h(r_(alpha,beta,1))*ftilde_(alpha,1,beta)(k,h,s). (M86a)

The latter source value is explicit: use M72's K_s(k,h,s), the two outside
leaf components, and d_s*Btilde_+(s,s)=-v^(4-s)*[2s+1]!/[s+1].
The corner k+h=s contributes zero because h(r) contains N-KH.

Finally ADD the untouched moving-color part
Vtriangle(s,13)+sum_(r=1..12)b_r(s)*Vtriangle(s,r) from M77.
The resulting expression is exactly L(n)-H(n), n=s+13. All four
middle-endpoint sums have now been explicitly evaluated for this target;
the four middle-Z coefficients, the resulting two-label terms, and their
upper/moving-color cancellation still have to be proved zero. In particular
M86 is a concrete smaller identity to prove, not a completed proof of
L=H or an assumption that its remaining expression vanishes.

Specialization guards for this rational calculation are explicit. On the
actual domain k,h<=s and max(k,h)<=m<=s, P_p-K and P_p-H have exponent
differences s+p-k and s+p-h, both at least p>=1. Distinct future poles
differ by q^s*(q^p-q^j), nonzero for p!=j. The factors 1-P_p and
1-qM have positive exponents s+p and m+1. In lambda(P_(p-1)), p>=2,
its other denominator differences are s+p-k and s+p-h, again positive.
The factors 1-q^u*N*K and 1-q^u*N*H in rho have u>=2. Every remaining
factorial denominator is within its stated supported domain. Hence the
rational coefficient identities specialize to the ACTUAL index units at
every natural s, without a generic-point exception. The only extra operator
denominator is a_13(s), already handled by M3. At the p=1 upper flux one
must still use the explicitly canceled M83c, as done above.
No Jones value, channel value Z, or value of the target difference is
divided out. The scalar transports are proved from the factorial and
endpoint factors and then multiplied by the other actual components,
whether or not those components themselves vanish.

Transcription audit: `aj/bench/certificate_811_manual_middle_poles.py` uses
only standard-library exact Fractions. At v=2 and3/2 and s<=2 it passed
312 color readouts,392 scalar color ratios,28 untwisted product sums,
28 closed middle moments,728 coefficient-identity evaluations and364
finite pole-removal sums. The color and pole checks include EVERY shift
r=1,...,13 and all supported k,h, including s=0 and upper/lower corners.
The rational identity checks are transcription audits at two extra M values,
not proofs by interpolation; the proofs are the pole, polynomial-part and
finite reindexing arguments above. No raw operator, Jones color, finite
field, Lean build or new heavy CAS job was evaluated by this audit.

## M87. NEW HAND PRIMITIVE: a quadratic identity for the remaining coupled channel

M86 still contains Z_3(s,k,h). Its independent defining sum admits the
following primitive, for arbitrary natural k,h,j:

    Pi2(k,h,j)=(-1)^j*v^(3*j^2)*[j]
                    *[j+k]![j+h]!*rf(j-k-1)*rf(j-h-1).

This primitive is zero at j=0, including k=h=0. Its upper value is

    Theta(s;k,h)=(-1)^(s+1)*v^(3*(s+1)^2)*[s+1]
                  *[s+k+1]![s+h+1]!*rf(s-k)*rf(s-h).   (M87a)

Put beta=v+v^-1 and U=delta^2*X+beta. Define

    A_(k,h)(X)=v^2*(U^2-1)-v*(1+q^k+q^h)*U
                                         +q^k+q^h+q^(k+h).

The global summand identity is

    Pi2(j+1)-Pi2(j)
       =-v^(k+h+1)/delta^2
           *t_3((k,h),j)*A_(k,h)(Lambda_j).            (M87b)

Here is the complete scalar calculation. Factor
omega_3(j)*[j+k]![j+h]!*rf(j-k)*rf(j-h) out of the left side using
factorial successors and rf_prev. Its remaining coefficient is

    -v^(3*j+3)*[j+1][j+k+1][j+h+1]
                             -v^(-3*j)*[j][j-k][j-h].

Set x=v^(2j+1), K=q^k,H=q^h. Expanding the three quantum integers
in each term gives this coefficient as

    -(C3*(x^3-x^-3)+C2*(x^2-x^-2)+C1*(x-x^-1))/delta^3,
    C3=v^(k+h+3),
    C2=-v^(k+h+2)*(1+K+H),
    C1=v^(k+h+1)*(K+H+K*H).

The two constant terms cancel. Divide only by the globally nonzero delta,
and use [2j+1]=(x-x^-1)/delta,
(x^3-x^-3)/(x-x^-1)=(x+x^-1)^2-1 and
(x^2-x^-2)/(x-x^-1)=x+x^-1. This proves M87b. Equivalently multiply
these last identities through, so no special-index quotient is required.
The use of rf_prev makes the proof valid even at zero-supported labels.

Finite telescoping now proves the actual moment identity

    sum_(j=0..s) t_3((k,h),j)*A_(k,h)(Lambda_j)
                           =-delta^2*v^(-k-h-1)*Theta(s;k,h). (M87*)

The extra [j] in Pi2 is essential: it gives the antisymmetric Laurent
numerator above. The product of two one-incident primitives without this
factor would not give the claimed quadratic polynomial. No recurrence
for Jones or for L-H is being assumed in this calculation.

## M88. Explicit label transports for the remaining actual channel

Write A_(k,h)(X)=a2*X^2+a1*X+a0, explicitly

    a2=v^2*delta^4,
    a1=delta^2*(2*v^2*beta-v*(1+q^k+q^h)),
    a0=v^2*(beta^2-1)-v*(1+q^k+q^h)*beta+q^k+q^h+q^(k+h).

The Newton identities, before summation, are

    X*P_k=P_(k+1)+Lambda_k*P_k,
    X^2*P_k=P_(k+2)+(Lambda_k+Lambda_(k+1))*P_(k+1)+Lambda_k^2*P_k.

Consequently M87 proves, for Z(k,h)=Z_3(s,k,h),

    D2*Z(k+2,h)+D1*Z(k+1,h)+D0*Z(k,h)=c*Theta(s;k,h),
    D2=a2,
    D1=a2*(Lambda_k+Lambda_(k+1))+a1,
    D0=a2*Lambda_k^2+a1*Lambda_k+a0,
    c=-delta^2*v^(-k-h-1).                              (M88a)

Its leading coefficient v^2*delta^4 is nonzero, independently of all labels.
It therefore solves for Z(k+2,h) at every natural s,k,h, including the
supported upper endpoints. This is derived from the actual finite source.

There is also the immediate two-label identity

    Z(k,h+1)=Z(k+1,h)+(Lambda_k-Lambda_h)*Z(k,h),        (M88b)

obtained by subtracting P_(k+1)*P_h and P_k*P_(h+1). Theta has global
shifts Theta(k+1,h)=[s+k+2][s-k]*Theta(k,h), and the analogous h shift,
by the same factorial/rf successor identities. These give a completely
explicit three-component ACTUAL channel vector z=(Z(k,h),Z(k+1,h),Theta):

    z(k+1,h)=[[0,1,0],[-D0/D2,-D1/D2,c/D2],
                     [0,0,[s+k+2][s-k]]]*z(k,h),

    z(k,h+1)=[[Lambda_k-Lambda_h,1,0],
       [-D0/D2,Lambda_(k+1)-Lambda_h-D1/D2,c/D2],
                     [0,0,[s+h+2][s-h]]]*z(k,h).      (M88c)

Every divisor is the fixed nonzero D2. The matrices are valid at lower
and upper support, without a guessed denominator or a new boundary assumption.
Together with the already proved outside-leaf shifts, they provide exact
label transports for the specific coupled terms still present in M86.
They do not prove that M86's actual raw coefficient combination cancels;
that coefficient reduction and the retained boundary cancellation remain open.

The same small exact audit now additionally checks300 instances of the
GLOBAL primitive identity M87b and648 coordinates of the two actual channel
transports M88c, at v=2 and3/2. It includes zero-supported labels beyond
s and the first/last supported terms. All passed; the arbitrary-index
proof is the displayed Laurent expansion and finite telescoping.

## M89. Compact q-index matrices for those same coupled terms

The coefficients in M88 simplify before any large operator arithmetic.
For K=q^k,H=q^h,N=q^s, direct substitution gives

    D0=d(K,H)=(1-q*K)*(1-q*K*H)/(q^2*K^2),
    D1=v*delta^2*b(K,H),
    b(K,H)=(q^-1+q^-2)/K+q*K-1-H.

To check D0, set y=v*(delta^2*Lambda_k+beta)=q^-1/K+K in M87's
polynomial. Its value is y^2-(1+K+H)*y+K+H+KH-q^-1, which cancels to
(q^-1/K-1)*(q^-1/K-H). The displayed b follows by collecting the
Lambda_k and Lambda_(k+1) terms in D1.

Set c=-delta^2*v^(-k-h-1) as in M88 and use the actual nonzero gauge

    zcal(k,h)=(v*delta^2)^(k+h)
                        *(Z(k,h),v*delta^2*Z(k+1,h),c*Theta(s;k,h)).

Then M88c becomes zcal(k+1,h)=Ak*zcal(k,h),
zcal(k,h+1)=Ah*zcal(k,h), with NO square-root index units:

    Ak=[[0,1,0],[-d,-b,1],[0,0,T(K)]],
    Ah=[[eta(K,H),1,0],[-d,e(K,H),1],[0,0,T(H)]],
    eta(K,H)=q^-1*(K^-1-H^-1)+K-H,
    e(K,H)=1-q^-1/K-q^-1/H,
    T(L)=q^-1*N^-1*(1-q^2*N*L)*(1-N/L).              (M89*)

All entries lie in Q(q,N,K,H). To see the gauge cancellation, each
ungauged k or h step has the common factor(v*delta^2)^-1. Its new gauge
power cancels this factor. The endpoint row uses delta^2*[s+Lindex+2]*
[s-Lindex]=T(L), and the second h row uses eta(qK,H)-b(K,H)=e(K,H).

No division by T(K) or T(H) is used, so the zero upper-endpoint factors
remain valid. These matrices are a simpler exact representation of the
already proved M88 source transport, not an extra proof of annihilation.
They give a characteristic-zero rational coefficient format for reducing
the actual coupled terms still present in M86.

The audit independently substituted these q-only matrices against the
actual gauged finite channel vectors in648 coordinates, including support
endpoints and zero-supported labels. All passed. This checks the gauge
transcription; the proof is the explicit diagonal transformation above.

For coefficient reduction these matrices also commute as RATIONAL MATRICES,
not only after application to this actual source:

    Ah(qK,H)*Ak(K,H)=Ak(K,qH)*Ah(K,H).                (M89b)

Here N is fixed. Direct multiplication leaves the following scalar checks:

    eta(qK,H)-b(K,H)=e(K,H),
    e(qK,H)+b(K,qH)=T(H)-T(K),
    d(K,H)*(T(K)-T(H))+d(K,qH)*eta(K,H)=0,
    e(qK,H)*b(K,H)-b(K,qH)*e(K,H)=d(K,qH)-d(qK,H).

The first follows by collecting 1/K,K,H terms. The second follows from
T(K)-T(H)=(K-H)*(1-q^2*K*H)/(q*K*H). For the third, use
eta=(K-H)*(qKH-1)/(qKH) and the displayed factorizations of d(K,H)
and d(K,qH); the remaining factors are (1-qKH)+(qKH-1)=0.
For the fourth put a=q^-1/K. Both sides expand to

    -(1-q)*(a^2*(1+q)/q^2-a*(1+H*(1+q))/q+H).

The third diagonal coefficient is just T(K)*T(H), and the other entries
match directly. This proves full matrix compatibility without assuming
the three source components are independent. It is a local channel
identity; no bound on the Jones recurrence order is inferred from its size.

## M90. The genuine recursive H from thirteen initial values

The user resumes on2026-10-05 at06:13:04UTC with a120-minute hand-proof
interval, asks for project-history review first, and proposes unfolding the
recursive H. The requested review pause is08:13:04UTC.

For this part write H_rec for that actual recursive sequence, and U(n) for
the expression previously called H(n) in M30–M89. Use the same stored
indexing S(n)=J(n+1). For r<13 let b_r(s)=a_r(s)/a_13(s), as before.
Define WITHOUT an annihilation premise

    H_rec(i)=S(i),                         0<=i<13,
    H_rec(n)=-sum_(r=0..12) b_r(n-13)*H_rec(n-13+r), n>=13. (M90a)

All recursive arguments are strictly smaller than n; strong recursion on
Nat therefore defines one unique sequence. Every required a_13(s) is
nonzero by M3. Its only source inputs are S(0),...,S(12), i.e. the first
thirteen dimension-indexed colored Jones values J(1),...,J(13).
The old one-step predictor is instead

    U(n)=-sum_(r=0..12)b_r(n-13)*S(n-13+r).

H_rec and U need not be equal before S=H_rec is proved. The old discrepancy
Delta(n)=S(n)-U(n) is the explicitly reduced expression in M86. The
new GLOBAL error is D(n)=S(n)-H_rec(n). These symbols must not be conflated.
The raw operator annihilates H_rec by its defining recursion. This says
nothing yet about its annihilation of the independently defined S.

## M91. Fully unfold H_rec as paths or a companion-matrix product

For n>=13 and a jump d in {1,...,13}, put

    c(n,d)=-b_(13-d)(n-13).

A seed path is n=n_0>n_1>...>n_l=i, with jumps1..13, all nonterminal
nodes at least13, and terminal i<13. Its weight is
product_(j=0..l-1)c(n_j,n_j-n_(j+1)). For n<13 take the single length-zero
path to i=n with weight1. Strict descent makes every path finite; its
length is at most n-12 when n>=13. Repeated substitution, or strong
induction grouping paths by their first jump, proves the explicit formula

    H_rec(n)=sum_(i=0..12) S(i)
                   *sum_(seed paths n to i) weight(path).             (M91a)

This expression uses only the thirteen seeds and the stored coefficients.
It is not the fourteen-source formula of M30. Fully enumerating paths
duplicates subproblems; memoized evaluation of M90 uses thirteen products
and additions per new index, counted as field operations. Coefficient
evaluation and growth of rational-function sizes are separate costs.

For a compact exact unfolding, form the13 by13 row-shift matrix C(s):
C(s)[j,j+1]=1 for j<12, C(s)[12,r]=-b_r(s), and all other entries zero.
With column V_H(s)=(H_rec(s),...,H_rec(s+12)), the definition gives

    V_H(s+1)=C(s)*V_H(s),
    Phi(0)=I, Phi(t+1)=C(t)*Phi(t),
    H_rec(n)=e_12^T*Phi(n-12)*(S(0),...,S(12))^T, n>=12. (M91b)

The ordered product is Phi(t)=C(t-1)*...*C(0), not the reverse order.
For n<12 use the stated seeds. The recurrence proof of M91b is just the
shift of the first twelve coordinates and the explicit final row.
This is a fixed-size matrix product for the desired recursive algorithm.

The existing Lean Casoratian.fundState/fundSeq constructs solutions from
coordinate-basis initial vectors, and fundSeq_rec verifies their defining
recurrence at each nonzero leading coefficient. It is an existing generic
foundation for M91b; it does not bind this fundamental system to S or prove
the actual all-index equality S=H_rec.

## M92. Exact unrolling of the GLOBAL error, with no source recurrence premise

Direct subtraction of M90 from the definition of Delta gives

    D(i)=0 for i<13,
    D(n)=Delta(n)-sum_(r=0..12)b_r(n-13)*D(n-13+r), n>=13. (M92a)

This is an inhomogeneous identity DERIVED from the two definitions, not a
supplied or guessed recurrence for a residual. Its forcing Delta is still
the independent finite-source expression that needs to be proved zero.

For13<=m<=n let K(n,m) be the sum of weights of all descending jump paths
from n to m, with the same c as M91. Include the length-zero path when
n=m, so K(n,n)=1. Unfolding M92 by grouping first jumps proves

    D(n)=sum_(m=13..n) K(n,m)*Delta(m).                 (M92b)

For n<13 its empty sum is0. The companion-state version is equally explicit:

    E(s)=(D(s),...,D(s+12))^T,
    E(s+1)=C(s)*E(s)+e_12*Delta(s+13), E(0)=0,
    E(s)=sum_(t=0..s-1) C(s-1)*...*C(t+1)*e_12*Delta(t+13). (M92c)

The product is empty when t=s-1. Thus, for13<=m<=n,
K(n,m)=e_12^T*C(n-13)*...*C(m-12)*e_12, with the empty product when m=n.

The first three explicit cases make the difference of definitions visible:

    D(13)=Delta(13),
    D(14)=Delta(14)-b_12(1)*Delta(13),
    D(15)=Delta(15)-b_12(2)*Delta(14)
                   +(b_12(2)*b_12(1)-b_11(2))*Delta(13).

For every cutoff t, vanishing of all Delta(13),...,Delta(t) is equivalent
to vanishing of all D(13),...,D(t). Proof: the finite transformation M92b
is triangular with diagonal1; alternatively M92a gives strong induction
in either direction. In particular forall n S(n)=H_rec(n) is equivalent
to forall n>=13 Delta(n)=0. This equivalence does not prove either side.
It does show precisely how a proof using a fully unfolded H would establish
the requested annihilator theorem, and how the completed source reductions
of Delta remain usable in that proof.

## M93. A denominator-free exact unfolding

Set A(s)=a_13(s) and P_n=product_(s=0..n-13)A(s) for n>=13, P_n=1
for n<13. Every P_n is nonzero by M3. Along a seed path each source index
n_j-13 occurs at most once, since its parent nodes decrease strictly.
Consequently its product of leading denominators divides P_n. Multiplying
M91a through gives the completely finite Laurent-polynomial expression

    P_n*H_rec(n)=sum_(i<13) S(i)*sum_(seed paths n to i)
       (-1)^l*product_(edges n_j to n_(j+1)) a_(13-(n_j-n_(j+1)))(n_j-13)
       *product_(s in {0,...,n-13} not used by the path) A(s). (M93a)

There are no inverses in this expression. The original coefficients and
initial colored Jones polynomials lie in Z[q,q^-1], so its whole right
side does too. This does not assert that P_n cancels out of H_rec.
It supplies a concrete polynomial equality that would suffice for the
unfolded proof: compare M93a with P_n*S(n), for every n.

For dynamic evaluation set T_n=P_n*H_rec(n). From M90 obtain

    T_n=-sum_(r=0..12)a_r(n-13)*(P_(n-1)/P_(n-13+r))*T_(n-13+r). (M93b)

Here each ratio is the ACTUAL polynomial product
product_(s=max(0,n-13+r-12)..n-14)A(s), with an empty product equal1.
Thus M93b is also division-free; it is a DAG compression of M93a.

M3 additionally determines P_n's unique leading term. For n>=13 it is

    8^(n-12)*q^(638*(n-12)+57*(n-13)*(n-12)).          (M93c)

This is the product of its n-12 unique leading terms and the exact sum of
the arithmetic progression0,...,n-13. It proves the clearing factor is
nonzero, without assigning any value to S-H_rec or assuming annihilation.
All formulas keep the immutable operator and the original Q-index convention.

## M94. Review of what was attempted and what an unfolded proof must supply

The inspected recent history progresses from exact raw/source bindings and
large finite-field/characteristic-zero source certificate work, to the
current manual channel contractions and target reduction M86. The inspected
direct CAS input and normalized unbounded job compare fourteen actual S
formulas. Neither defines H_rec or unfolds it from thirteen seeds.
The generic fundState construction mentioned in M91 predates this task;
no inspected8_11 endpoint equates it or a path product with the braid source.

An unfolded proof can work if one proves that the source S has the path
formula M91a, matrix-product formula M91b, or cleared formula M93a.
Those are precise independent targets. Defining V_S(s) as the window
(S(s),...,S(s+12)) and asserting V_S(s+1)=C(s)*V_S(s) would leave exactly
Delta(s+13)=0 as its last-row obligation; it would not finish the proof.
An independently derived presentation state with a proved map to C(s),
or a proved finite-sum/path identity, would finish that obligation.

Unfolding also expands the global discrepancy to M92b. It may be beneficial
if the weighted sum has a direct cancellation or determinant evaluation,
but the transformation's triangularity alone is not such an evaluation.
The work to pursue is the actual identity, not proof of a sequence defined
by the desired recurrence. M90–M93 put that actual recursive alternative
in the manual without adding it as a new unproved source hypothesis.

The small synthetic audit `aj/bench/certificate_811_manual_recursive_unfolding.py`
checked43 recursive/path values,43 cleared path identities,43 denominator-free
DAG values,43 global error unfoldings and133 companion-product coordinates,
at orders1,2,3 and13. Its24 nonzero local errors are intentional: the source
is not a recurrence solution. No knot operator or Jones value was evaluated.
The all-index proofs are the strong-recursion, path grouping and finite
matrix-product arguments above; these checks audit signs and index ranges.

## M95. Exact COLOR transport for the coupled source in M89

For old supported labels k,h<=s, split the defining channel at its new
vertex j=s+1. M87a's actual endpoint Theta gives

    Z_3(s+1,k,h)-Z_3(s,k,h)=c0*Theta(s;k,h),
    c0=v^(3*(s+1))*[2s+3]/([s+1][s+1-k][s+1-h]).

The second component uses P_(k+1)(Lambda_(s+1))=
[s+1-k][s+k+2]*P_k(Lambda_(s+1)), hence

    Z_3(s+1,k+1,h)-Z_3(s,k+1,h)=c1*Theta(s;k,h),
    c1=v^(3*(s+1))*[2s+3][s+k+2]/([s+1][s+1-h]).

This remains valid at k=s: the old Z(s,s+1,h) is zero, while the new
one is explicitly created by the displayed term. No unsupported old
channel is divided by. The independent endpoint ratio is

    Theta(s+1;k,h)/Theta(s;k,h)
      =-v^(3*(2s+3))*[s+2][s+k+2][s+h+2]
                                     /([s+1][s+1-k][s+1-h]).

All indices divided here are positive on k,h<=s. Under M89's zcal gauge
and c=-delta^2*v^(-k-h-1), these three identities give

    zcal_(s+1)(k,h)=Cz(N,K,H)*zcal_s(k,h),
    Cz=[[1,0,g0],[0,1,g1],[0,0,d0]],
    g0=-(1-q^3*N^2)
                   /(q^2*N*K*H*(1-q*N)*(1-q*N/K)*(1-q*N/H)),
    g1=-(1-q^3*N^2)*(1-q^2*N*K)
                   /(q^4*N^2*K*H*(1-q*N)*(1-q*N/H)),
    d0=-(1-q^2*N)*(1-q^2*N*K)*(1-q^2*N*H)
                   /(q^6*N^3*K*H*(1-q*N)*(1-q*N/K)*(1-q*N/H)). (M95*)

Derivation: the ungauged entries are c0/c, v*delta^2*c1/c and the
Theta ratio. Substituting quantum integers gives respectively the v powers
v^(2s+2k+2h+4), v^(4s+2k+2h+8), v^(6s+2k+2h+12), with minus signs.
They are the displayed q powers and index units. The common gauge
(v*delta^2)^(k+h) does not change under a color step. Thus this is an
explicit source-derived color rule, over exactly Q(q,N,K,H), independent
of the guessed operator. New labels k=s+1 or h=s+1 still require their
actual births; they are not obtained by specializing this old-domain chart.

## M96. A small ACTUAL source with complete label and color laws

Use tensor order (positive leaf, coupled channel, negative leaf), of sizes
2,3,2. Define the actual12-component source on0<=k,h<=s by

    G_s(k,h)=d_s*H_s(k)*H_s(h)*(v*delta^2)^(-k-h)
       *ytilde_+(s,k) tensor zcal_s(k,h) tensor ytilde_-(s,h). (M96a)

Its(0,0,0) component is precisely the M56 source summand; the middle gauge
cancels. Therefore S(s)=sum_(k,h=0..s)G_s(k,h)_(0,0,0) is independently
proved by M54–M56. This definition is not a state window built from S.

For a scalar label unit L put

    P_+(L)=[[-L^-1,-q^2],[0,N^-1*(1-q^2*N*L)*(1-N/L)]],
    P_-(L)=[[-q^2*L,-1],[0,N^-1*(1-q^2*N*L)*(1-N/L)]].

The actual endpoint gauge in M82 makes the leaf label matrices
v^-1*(1-q)^-2*P_+ and v*(1-q)^-2*P_- respectively. Also

    H_s(k+1)/H_s(k)=-N*K*(1-q)^4
                      /((1-N/K)*(1-q*K)^2*(1-q^2*N*K)),

by the exact factorial ratio -1/([s-k][k+1]^2[s+k+2]). Combining that
ratio, the source gauge and M89 proves the INTERIOR label transports

    G_s(k+1,h)=Mk*G_s(k,h),
    Mk=-q^2*N*K/((1-N/K)*(1-q*K)^2*(1-q^2*N*K))
                              *(P_+(K) tensor Ak tensor I_2),
    G_s(k,h+1)=Mh*G_s(k,h),
    Mh=-q*N*H/((1-N/H)*(1-q*H)^2*(1-q^2*N*H))
                              *(I_2 tensor Ah tensor P_-(H)).       (M96b)

The first uses k<s, the second h<s; all their denominator indices are
positive. The endpoint charts, and explicit facet values below, replace
any attempted division at k=s or h=s. The different q powers q^2 and q
come from v^-3 in the middle gauge and v^-1 or v in the leaf gauge.

On the old full square k,h<=s the COLOR transport is

    G_(s+1)(k,h)=Mcolor*G_s(k,h),
    Mcolor=rho_1*(Ctilde_+(N,K) tensor Cz(N,K,H)
                                          tensor Ctilde_-(N,H)),     (M96c)

with rho_1 from M82 and all matrices from M82/M95. These are twelve-by-twelve
matrices of explicit rational functions of q,N,K,H. Every law was derived
from the actual channel sums and quantum factorials, without an Ann premise.

For r>=0 set Color_r=Mcolor(q^(r-1)N)*...*Mcolor(N), with the K,H
arguments fixed and Color_0=I. The unchanged stored operator thus has the
ACTUAL common-square target row

    Rdirect=sum_(r=0..13)b_r(s)*e_(0,0,0)^T*Color_r.    (M96d)

Its four middle-coordinate1 entries are zero: the first row of every Cz
is(1,0,g0), and this property survives multiplication. The other eight
entries are explicit13-step rational products. This is the exact row,
not a matrix fitted at particular colors. Add the actual moving-label sums
Vtilde_1(s,13)+Vtilde_2(s,13)+sum_(r=1..12)b_r(Vtilde_1(s,r)+Vtilde_2(s,r))
from M59 to obtain precisely Delta(s+13).

The M86 representation is also a row against the SAME source G: its entries
are A_(alpha,beta) in middle-coordinate0, zero in coordinate1, and
-q^-1*zeta_(alpha,beta) in coordinate2, plus its separately retained upper
and triangular moving-layer terms. Indeed exact cancellation gives

    d_s*H_s(k)*H_s(h)*Theta(s;k,h)
                          =-(-1)^(k+h)*v^3/([k]!^2[h]!^2),
    G_s(k,h)_(alpha,2,beta)
       =(-1)^(k+h)*v^(4-k-h)*(1-q)^2/([k]!^2[h]!^2)
                         *u_alpha(k)*z_beta(h).                    (M96e)

M85's W is exactly -q^-1 times this scalar, so M86's correction terms
are now bound to the actual middle-endpoint component of G, rather than
introduced as an unrelated new source.

This closes the local source-definition/law task for a SMALL characteristic-zero
frame relevant to both proof routes. It does not show that its sum evolves
by the guessed13-component companion. Mcolor depends on k,h, and may not
be pulled outside the finite sum. A concrete rational divergence certificate,
or an independently proved source-to-companion map with all births, is still
required. Matrix size alone gives neither a recurrence-order bound nor Ann.

## M97. Explicit one-step births in this source

At a new color n, the new label facets are k=n or h=n in M56. Saturated
leaves and the middle channel use only their actual j=n vertex:

    H_n(n)*Z_(3epsilon)(n,n)=v^(3epsilon*n*(n+1))/[n]!^2,
    Z_3(n,n,h)=(-1)^n*v^(3*n*(n+1))*[2n+1]!*P_h(Lambda_n).

The other edge factor satisfies H_n(h)*P_h(Lambda_n)=
(-1)^h/([h]!^2[n+h+1]). Consequently the COMPLETE k=n facet is

    Lminus(n)=v^(3*n^2)*[2n+1]!/([n+1][n]!^2)
                       *sum_(h=0..n)(-1)^h*Z_-3(n,h)/([h]!^2[n+h+1]),

and the COMPLETE h=n facet is

    Lplus(n)=v^(-3*n*(n+2))*[2n+1]!/([n+1][n]!^2)
                       *sum_(k=0..n)(-1)^k*Z_3(n,k)/([k]!^2[n+k+1]).

Both include the corner, whose actual value is

    Corner(n)=v^(-3*n)*[2n+1]![2n]!/([n+1][n]!^4).

The exact new-label contribution is therefore

    Birth(n)=Lminus(n)+Lplus(n)-Corner(n).             (M97a)

The framing signs cancel as displayed; the positive and negative facets
have different v powers. This follows directly at every n, including n=0.
For n>=1 it is the difference between the full color-n square and its
old label square0<=k,h<=n-1, with no double counting of the corner.

M36's proved upper-edge kernel evaluates the finite transforms further.
Let

    B_alpha(n)=sum_(k=0..n)(-1)^k*Z_alpha(n,k)/([k]!^2[n+k+1]).

Since H_n(k)*P_k(Lambda_n)=(-1)^k/([k]!^2[n+k+1]), expand Z and interchange
the finite sums to obtain

    B_alpha(n)=sum_(j=0..n)[2j+1]*omega_alpha(j)*E_n(n,j)
      =[n]!^2*sum_(j=0..n)(-1)^((alpha+1)*j)*v^(alpha*j*(j+1))
                                  *[2j+1]/([n-j]![n+j+1]!).        (M97b)

For alpha=+/-3 its signs are all positive. This is a completed reduction
of EACH actual one-step birth from two nested leaf sums to a single
explicit finite sum. It is not a guessed expression for the birth or an
assumption that it vanishes. Repeated color steps in M96 accumulate these
actual births with their old-domain transport. Their final weighted
cancellation for the raw operator remains an obligation.

## M98. NEW HAND PROOF: both birth Gaussian sums have first-order recursions

Write (q;q)_m=product_(i=1..m)(1-q^i), m>=0. All these factors are
nonzero for the formal q=v^-2. Define the ACTUAL normalized birth moments

    W_+(n)=v^n*B_3(n),     W_-(n)=v^(-n)*B_-3(n).

From M97b and [m]!=v^(m*(m-1)/2)*(q;q)_m/(1-q)^m obtain

    W_+(n)=sum_(j=0..n) (1-q^(2j+1))*tau(n,j),
    tau(n,j)=(q;q)_n^2*q^(-j*(j+2))
                              /((q;q)_(n-j)*(q;q)_(n+j+1)).        (M98a)

Extend tau by0 for j>n. The exponent calculation is explicit: the two
denominator factorial powers total n^2+j^2+j, the summand numerator
power is3j(j+1)+2j, and [n]!^2 contributes n(n-1). The remaining
v power is -n+2j(j+2); multiplication by v^n gives the displayed q power.
All (1-q) powers cancel.

For n>=0 set A=q^(n+1), J=q^j, and use the actual largest color n+1.
The exact old-color ratio and summation-index ratio are

    tau(n,j)/tau(n+1,j)
       =(1-A/J)*(1-q*A*J)/(1-A)^2,
    tau(n+1,j+1)/tau(n+1,j)
       =q^-3*(J-A)/(J^3*(1-q^2*A*J)).                (M98b)

The first holds on the old support. At j=n+1 its canceled numerator
1-A/J=0 gives the old supported zero without division by tau(n,j).
The second holds through the upper endpoint j=n+1, where the next tau
is zero. All remaining divided factors have positive q exponents.

Choose the EXPLICIT finite primitive

    F(j)=q*J^2*(1-q*A*J)*tau(n+1,j).

Multiplying its shifted factor by M98b cancels1-q^2*A*J, leaving

    F(j+1)-F(j)=tau(n+1,j)
                        *(1-A/J-q*J^2+q^2*A*J^3).

The elementary polynomial identity

    (1-q*J^2)*((1-A/J)*(1-q*A*J)-q*A^2)
                       =1-A/J-q*J^2+q^2*A*J^3

therefore proves the GLOBAL pointwise relation, for0<=j<=n+1,

    (1-A)^2*(1-q*J^2)*tau(n,j)
           -q*A^2*(1-q*J^2)*tau(n+1,j)=F(j+1)-F(j).

Its upper flux F(n+2) is0 by actual tau support, with a finite multiplier.
Its lower flux is NOT zero: tau(n+1,0)=1/(1-qA), so F(0)=q.
Finite summation proves

    (1-q^(n+1))^2*W_+(n)-q^(2n+3)*W_+(n+1)=-q,
    W_+(0)=1.                                         (M98c)

This is a proved first-order INHOMOGENEOUS recurrence for an independently
defined finite birth sum. It is not a recurrence guessed for Jones or
assumed for the target discrepancy. Its leading q power never vanishes.

Quantum integers and factorials are fixed by v -> v^-1. Thus
W_-(n)=W_+(n) with q replaced by q^-1. Apply that field involution to
M98c and multiply by q^(2n+3) to get

    W_-(n+1)=q*(1-q^(n+1))^2*W_-(n)+q^(2n+2),
    W_-(0)=1.                                         (M98d)

Both recursions are now proved at EVERY natural index, from their finite
sum definitions and their explicit boundary values. They compute the two
actual birth moments from one initial value each, without any Jones Ann
premise or sampled extrapolation.

## M99. Fully unfolded birth evaluation and pure-q boundary formula

Solve M98c forward and let a_n=q^(-2n-3)*(1-q^(n+1))^2.
Its product from0 to n-1 is q^(-n*(n+2))*(q;q)_n^2. Divide the n-th
value by this nonzero product and telescope the inhomogeneous increments:

    W_+(n)=q^(-n*(n+2))*(q;q)_n^2
                           *sum_(k=0..n)q^(k^2)/(q;q)_k^2.          (M99a)

For its increment at step j, the normalized forcing is
q^(-2j-2)/[q^(-(j+1)*(j+3))*(q;q)_(j+1)^2]
=q^((j+1)^2)/(q;q)_(j+1)^2. The initial1 is the k=0 term.

The inverse-base Pochhammer identity
(q^-1;q^-1)_n=(-1)^n*q^(-n*(n+1)/2)*(q;q)_n
then gives from the same field involution

    W_-(n)=q^n*(q;q)_n^2*sum_(k=0..n)q^k/(q;q)_k^2.  (M99b)

This is an actual successful recursive unfolding: the independent Gaussian
sum M97b equals the unfolded one-seed recurrence formula for all n.
Its proof consists of M98's finite telescope and the scalar product above.
It is a completed part of the source boundary calculation, not a proof
of the unrelated thirteen-seed equality S=H_rec.

For a fully q-index boundary let

    f_n=(q;q)_(2n+1)/(1-q^(n+1)),
    A_n=sum_(k=0..n)q^k/(q;q)_k^2,
    B_n=sum_(k=0..n)q^(k^2)/(q;q)_k^2.

Substitution in the already proved M97a yields the concrete formula

    Birth(n)=f_n*(q^(-2n^2)*A_n+q^n*B_n
                  -q^(-n^2+n)*(q;q)_(2n)/(q;q)_n^4).  (M99*)

To check every phase, the common facet prefactor from M97 is
[2n+1]!/([n+1][n]!^2)=v^(n^2+n)*f_n/(q;q)_n^2.
Its negative-leaf term multiplies v^(3n^2+n)*W_-, giving q^(-2n^2)*f_n*A_n.
Its positive-leaf term multiplies v^(-3n^2-7n)*W_+, giving q^n*f_n*B_n.
The corner uses [2n]!/[n]!^2=v^(n^2)*(q;q)_(2n)/(q;q)_n^2,
giving exactly the third term. This also returns Birth(0)=1.
No remaining quantum factorial or nested channel sum occurs in M99*.

The small exact source audit also checked54 pointwise birth flux coordinates,
24 scalar recursions,24 unfolded Gaussian values and12 pure-q birth values
against the independent source definitions. These audit signs and shifts;
the quantified proofs are the finite telescope and product arguments above.

## M100. HAND PROOF: evaluate an actual endpoint source coordinate

This section evaluates the sum of G_(1,2,1) in the twelve-component
source, not a synthetic solution of the proposed Jones recurrence. First
prove the needed terminating scalar identity directly. Write

    (a;q)_k=product_(i=0..k-1)(1-a*q^i),
    U_s(k)=(q^-s;q)_k*(q^(s+2);q)_k/(q;q)_k^2,
    F_s(z)=sum_(k=0..s) U_s(k)*z^k.

All these are finite expressions over Q(q). Empty products are1. The
terminating factor permits U_s(k)=0 for k>s, with no negative factorial.

For arbitrary parameters a,c over Q(q,c), establish

    sum_(k=0..s)(q^-s;q)_k*(a;q)_k*q^k
                  /((q;q)_k*(c;q)_k)
      =product_(j=0..s-1)(a-c*q^j)/(c;q)_s.             (M100a)

Here is a proof, rather than an appeal to a named summation formula. The
finite q-binomial identity is

    sum_(k=0..s)(q^-s;q)_k*z^k/(q;q)_k=(z*q^-s;q)_s.

Prove it by induction on s: its coefficients c_(s,k) obey
c_(s+1,k)=c_(s,k)-q^(-s-1)*c_(s,k-1), with coefficients outside
0..s equal zero. For1<=k<=s divide by c_(s,k) and use
c_(s,k-1)/c_(s,k)=(1-q^k)/(1-q^(-s+k-1)); the resulting numerator
is1-q^(-s-1). The constant and k=s+1 coefficients give the same recurrence
directly. Multiplication of the right product by1-z*q^(-s-1) proves
the induction step.

The left side of M100a is a polynomial in a of degree at most s. At
a=c*q^t,0<=t<s, its parameter ratio is

    (c*q^t;q)_k/(c;q)_k=(c*q^k;q)_t/(c;q)_t.

This is a polynomial in q^k of degree t. Each of its monomials therefore
has sum proportional to (q^(u+1-s);q)_s for0<=u<=t<s, by the just-proved
q-binomial identity. That product contains1-q^0 and is zero. Thus the
polynomial has the s distinct roots c,cq,...,cq^(s-1). Its leading
coefficient comes only from k=s. Using

    (q^-s;q)_s=(-1)^s*q^(-s*(s+1)/2)*(q;q)_s,
    leading_a((a;q)_s)=(-1)^s*q^(s*(s-1)/2)

shows that coefficient is1/(c;q)_s. This proves M100a, including s=0.

Set a=q^(s+2),c=q and evaluate the product. It gives

    F_s(q)=(-1)^s*q^(s*(s+1)/2)
                        *(1-q^(s+1))/(1-q).            (M100b)

Now substitute q^-1 for q in this proved equality. The coefficient U_s(k)
is invariant under this substitution: converting its two numerator
Pochhammer products contributes q^(-2k-k*(k-1)), exactly the factor
from its two denominator products. Consequently the substituted left
side is F_s(q^-1), and

    F_s(q^-1)=(-1)^s*q^(-s*(s+3)/2)
                        *(1-q^(s+1))/(1-q).            (M100c)

To evaluate the missing z=1 value use an actual finite flux. Put N=q^s,
H=q^h, g(H)=(1-H)^2/H. The ratio of successive U_s terms is

    lambda(H)=(1-H/N)*(1-q^2*N*H)/(1-q*H)^2.

The elementary difference is

    lambda(H)*g(qH)-g(H)
      =(q^-1-1)/H+2-1/(qN)-qN+(q-1)*H.

Multiplication by U_s(h) and summation gives zero: the lower flux is
g(1)*U_s(0)=0, and the upper flux contains U_s(s+1)=0. Thus

    (2-1/(qN)-qN)*F_s(1)
      =(1-q)*(F_s(q)-q^-1*F_s(q^-1)).

The multiplier is -(1-qN)^2/(qN), nonzero over Q(q) for every s>=0.
Substitute M100b/c and simplify to obtain

    F_s(1)=(-1)^s*q^(-s*(s+1)/2)
                     *(1-q^((s+1)^2))/(1-q^(s+1)).     (M100d)

Now bind this directly to the actual source. M96e gives
G_(1,2,1)=(-1)^(k+h)*v^(4-k-h)*(1-q)^2
          *Btilde_+(s,k)*Btilde_-(s,h)/([k]!^2*[h]!^2).
The endpoint definitions cancel both color phases and both color signs.
Their remaining v exponent is h-k, so this coordinate is

    G_(1,2,1)(s,k,h)
       =q^(-s-2)*(1-q^(s+1))^2*q^k*U_s(k)*U_s(h).    (M100e)

For explicit factorial verification,
(-1)^k*[s+k+1]!/([s-k]!*[k]!^2)=[s+1]*U_s(k).
The two sides have the same k=0 value and their successive ratios both
equal (1-q^(k-s))*(1-q^(s+k+2))/(1-q^(k+1))^2.
Also v^4*(1-q)^2*[s+1]^2=q^(-s-2)*(1-q^(s+1))^2.
There is no use of Ann(S) in any of these bindings. Summing M100e and
using M100b/d proves the closed actual endpoint moment

    sum_(k,h=0..s)G_(1,2,1)(s,k,h)
      =q^(-s-2)*(1-q^(s+1))^2
                      *(1-q^((s+1)^2))/(1-q).         (M100f)

This removes the constant-weight moment of one genuine target source
coordinate. It does not evaluate its arbitrary rationally weighted
moments, and does not establish the fourteen-coefficient target vanishing.

## M101. All polynomial moments of the endpoint source, not only its constant

Retain a=q^(s+2)=q^2*N and U_s from M100. For any fixed i>=0 define
the polynomial V_i(K)=(a*K;q)_i. The elementary product identity

    (a;q)_k*(a*q^k;q)_i=(a;q)_i*(a*q^i;q)_k

and M100a give an exact finite moment. In a format with only i factors,

    sum_(k=0..s)q^k*U_s(k)*V_i(q^k)=F_s(q)*R_i(q,N),
    R_i=N^i*(q^2*N;q)_i*(q^(-i-1)/N;q)_i
                                      /(q^(-i-1);q)_i. (M101a)

For the ratio calculation use the global product identity
(x*q^-i;q)_s/(x;q)_s=(x*q^-i;q)_i/(x*q^(s-i);q)_i
with x=q^(-s-1). This is equality of two rearrangements of finite
products, so remains valid when i>s. The denominator on the right is
(q^(-i-1);q)_i, whose exponents range from-i-1 to-2 and are never zero.
The factor q^(is) is N^i. Thus no large-index factorial or unproved
parameter continuation is concealed in R_i.

The polynomials V_0,...,V_t form a basis of polynomials of degree<=t:
V_i has nonzero leading coefficient (-a)^i*q^(i*(i-1)/2). Subtract
the leading multiple successively to expand any P(K)=sum_i p_i*V_i(K).
Its weighted moment therefore has the bounded-size evaluation

    sum q^k*U_s(k)*P(q^k)=F_s(q)*sum_i p_i*R_i.       (M101b)

The unweighted moment follows without another unknown sum. Write
P(K)=P(0)+K*P_1(K). Then

    sum U_s(k)*P(q^k)=P(0)*F_s(1)
                               +F_s(q)*sum_i p'_i*R_i, (M101c)

where P_1=sum_i p'_i*V_i, and F_s(1) is the evaluated M100d.
Both formulas include s=0 and degrees greater than s. They are proved
from the actual terminating sums, independently of the guessed operator.

Consequently every polynomially weighted double moment of G_(1,2,1)
is evaluated by finitely many such scalar moments. Expand a two-variable
polynomial into K^u*H^w, apply M101b to K and M101c to H, and multiply
by the actual source factor q^(-s-2)*(1-qN)^2 from M100e. The number
of evaluations depends on the polynomial degrees, not the color s.
This closes the whole polynomial class of that actual coordinate. The
target can also have rational poles, which require the next reduction.

## M102. Exact removal of future-minus poles, with its nonzero last boundary

Fix s>=0 and write P_p=q^p*N for p>=1. These are outside the supported
labels K=q^k,0<=k<=s. The source weights for the two endpoint variables
are t_-(k)=U_s(k) and t_+(k)=q^k*U_s(k). Their ratios at k<s are

    lambda_e(K)=e*(1-K/N)*(1-a*K)/(1-qK)^2,
    e=1 for t_- and e=q for t_+.

Use the concrete bottom-zero profile

    g_p(K)=(1-K)^2/(1-K/P_p),
    D_e g_p(K)=lambda_e(K)*g_p(qK)-g_p(K).          (M102a)

For p>=2 this rational difference has poles only at P_p and P_(p-1),
and polynomial part of degree<=1. Its principal coefficient at P_p
is exactly -(1-P_p)^2 in the basis1/(1-K/P_p). Hence a target pole
r/(1-K/P_p) is removed by subtracting D_e of
-r*g_p/(1-P_p)^2. The possible remaining pole is one step nearer
the upper support. All denominators1-P_p are nonzero after N=q^s.
Start at the largest p and descend; the profiles always have zero bottom
value because g_p(1)=0. This gives an explicit finite reduction of any
proper rational weight with SIMPLE poles among P_1,...,P_t to a polynomial
of degree<=1. An existing polynomial part is carried along and is evaluated
by M101. The coefficients may lie in any characteristic-zero extension of
Q(q,N) independent of the reduced label; no numerical specialization is used.

At p=1 the apparent shifted pole is K=N. It cancels exactly against
1-K/N in lambda_e:

    lambda_e(K)*g_1(qK)=e*(1-a*K),
    D_e g_1=e*(1-a*K)-(1-K)^2/(1-K/(qN)).           (M102b)

Do NOT treat its top flux as zero by multiplying a zero supported term
by an undefined g_1(qN). At k<s the ordinary flux is
t_e(k+1)*g_1(q^(k+1)). At the last step define its finite, canceled
value from M102b, namely

    topFlux_-=U_s(s)*(1-q^2*N^2),
    topFlux_+=q^(s+1)*U_s(s)*(1-q^2*N^2).           (M102c)

Then the pointwise difference identity holds at k=s as well as in the
interior, with the first term on that last line defined by this explicit
value. Thus summing D_e g_1 against t_e yields M102c, not zero. For
p>=2 the shifted top denominator is nonzero, lambda_e(N)=0, and its
top flux really is zero. The entire descending-pole calculation therefore
retains only the coefficient of g_1 times M102c as its boundary.

This last value is already an explicit product. Let
C_s=(q;q)_(2s+2)/(q;q)_(s+1)^2. Directly evaluating the terminating
last term gives

    topFlux_-=(-1)^s*q^(-s*(s+1)/2)*(1-qN)*C_s,
    topFlux_+=q^(s+1)*topFlux_-.                    (M102d)

As a check and an explicit useful base pole, polynomial division gives
g_1=-P_1*K+2P_1-P_1^2+(1-P_1)^2/(1-K/P_1).
Consequently M102b at e=1, summed using M100b/d and M102d, proves

    sum_(k=0..s)U_s(k)/(1-q^k/(qN))
       =(-1)^s*q^(-s*(s+1)/2)*(1-C_s)/(1-qN).       (M102e)

The cancellation uses q^(s+1)*q^(s*(s+1))=q^((s+1)^2).
At s=0 both sides give -q/(1-q); the retained top flux is essential.
This is a full hand evaluation of the simple future-minus pole class,
not a claim that the whole target lies in that class. Future-plus poles
1-q^p*N*K, and the other coupled source coordinates, still require their
own reduction and the particular raw coefficients still must cancel.

## M103. Future-plus reduction leaves one explicitly defined scalar sum

For the same U_s and e=1 or q, put L_p=1/(q^p*N), p>=2. Use
h_(p-1)(K)=(1-K)^2/(1-K/L_(p-1)) to remove a pole at L_p,
p>=3. Its difference is

    D_e h_(p-1)=e*(1-K/N)*(1-aK)/(1-K/L_p)
                                  -(1-K)^2/(1-K/L_(p-1)).

The coefficient of1/(1-K/L_p) is
e*(1-L_p/N)*(1-a*L_p). It is nonzero for p>=3: its two potentially
vanishing powers are q^(-p-2s) and q^(2-p), neither equal1.
The only other pole is L_(p-1); the polynomial part has degree<=1.
Descend from the largest p to3. Every profile has bottom zero and a
regular top denominator1-q^p*N^2, so all these summed differences have
ZERO top contribution. This is unlike M102's last future-minus pole.

At L_2, the shifted numerator contains1-aK, so a profile at L_1
cannot remove the L_2 pole. Retain it as the explicit actual finite sum

    R_s=sum_(k=0..s)U_s(k)/(1-a*q^k), a=q^2*N.       (M103a)

This definition is not a guessed recurrence. Its denominators have
exponents s+k+2>0 and are all nonzero over Q(q). The corresponding
weighted moment is already related to it by a pointwise identity:

    sum q^k*U_s(k)/(1-a*q^k)=(R_s-F_s(1))/a.         (M103b)

Together M101–M103 completely reduce a scalar rational weight with a
polynomial part and SIMPLE poles among q^p*N (p>=1) and1/(q^p*N)
(p>=2). Its moment is a known polynomial moment, the explicit M102d
last boundary, and a rational multiple of R_s (or M103b). The next
section derives a recursion for this actual remaining sum, not for Jones.

## M104. HAND PROOF: the actual residual endpoint sum has a first-order law

Let Z_s=(-1)^s*q^(-s*(s+1)/2), P=qN, a=q^2*N,
D3=1-q^3*N^2, D4=1-q^4*N^2. At each old k<=s, finite-product
cancellation in the definition gives

    U_(s+1)(k)/U_s(k)
      =C*(1-a*K)/(1-K/P), C=(1-1/P)/(1-a).          (M104a)

This formula only divides nonzero supported U_s(k). Split R_(s+1)
into its old labels0..s and its one new label s+1. The old weight is
C*(1-aK)/((1-K/P)*(1-aqK)). Its partial fractions are

    (1-aK)/((1-K/P)*(1-aqK))
         =A/(1-K/P)+B/(1-aqK),
    A=D3/D4, B=q^3*N^2*(1-q)/D4.                  (M104b)

These coefficients satisfy A+B=1 and A*aq+B/P=a, so this identity
is verified simply by multiplying denominators.

The second fraction is the p=3 case of M103. Its bottom-zero profile
h_2=(1-K)^2/(1-aK) has zero upper flux, and direct division gives

    D_1 h_2=c0+c1*K+r3/(1-aqK)+r2/(1-aK),
    c0=(1-P)^2/(q^3*N^2), c1=(1-q)/a,
    r3=D3*(1-q)/(q^4*N^2), r2=-(1-a)^2/a^2.

Therefore, for R3=sum U_s(k)/(1-aq*q^k),

    R3=-r2/r3*R_s-(c0*F_s(1)+c1*F_s(q))/r3.       (M104c)

M102e supplies the first old fraction. The one new term is also explicit:

    U_(s+1)(s+1)/(1-q^4*N^2)
        =-Z_s*D3*C_s/(P*(1-a)*D4),
    C_s=(q;q)_(2s+2)/(q;q)_(s+1)^2.                (M104d)

To see its exponent, U_(s+1)(s+1) is
(-1)^(s+1)*q^(-(s+1)*(s+2)/2)*(q;q)_(2s+3)
/((q;q)_(s+2)*(q;q)_(s+1)). Relative to Z_s this is
-D3*C_s/(P*(1-a)). No unsupported old-chart formula is used at the birth.

Substitute M104b/c/d and M102e into the exact old-plus-new sum. The
C_s terms cancel between the old future-minus moment and the new endpoint.
The coefficient of R_s is
-q^2*N*(1-P)*(1-a)/(D3*D4). The remaining terms first take the form

    -Z_s*D3/(P*(1-a)*D4)
    +q^3*N*(1-P)^3/( (1-a)*D3*D4 )*F_s(1)
    +q^4*N^2*(1-P)*(1-q)/( (1-a)*D3*D4 )*F_s(q).

Writing Y_s=(-1)^s*q^(s*(s+1)/2), M100 gives
F_s(q)=Y_s*(1-P)/(1-q) and
F_s(1)=(Z_s-P*Y_s)/(1-P). The Y_s terms cancel. The remaining
numerator factors as

    -D3^2+q^4*N^2*(1-P)^2
       =-(1-a)*(1+q^2*N-2q^3*N^2).

This proves the all-index source identity

    R_(s+1)=-q^2*N*(1-qN)*(1-q^2*N)/(D3*D4)*R_s
                -Z_s*(1+q^2*N-2q^3*N^2)/(qN*D3*D4). (M104e)

Normalize T_s=R_s/Z_s; Z_(s+1)=-Z_s/(qN). The same independently
derived identity becomes the inexpensive recursion

    T_0=1/(1-q^2),
    T_(s+1)=q^3*N^2*(1-qN)*(1-q^2*N)/(D3*D4)*T_s
                         +(1+q^2*N-2q^3*N^2)/(D3*D4). (M104f)

All displayed divisors are nonzero for N=q^s,s>=0. This is a successful
source-derived recursive evaluation: its equality to R_s/Z_s was proved
from the terminating sum and its actual endpoint. It is not a supplied
residual recurrence for Ahat*S and does not assume that target zero.

For an explicit unfolding, the product of homogeneous coefficients in
M104f through s=n-1 is

    h_n=q^(n*(n+2))*(1-q^2)*(q;q)_n*(q;q)_(n+1)/(q;q)_(2n+2).

Thus T_n=h_n*(T_0+sum_(i=0..n-1)d_i/h_(i+1)), where d_i is the
displayed forcing term in M104f at N=q^i. This follows by division
and telescoping and gives another fully specified expression for the
actual source sum. It is not the thirteen-seed H_rec of M90.

## M105. HAND PROOF: eliminate both endpoint leaves of the coupled source

The generalized second terminating identity M100a also proves its first
form, with no new summation assumption. Substitute q^-1,a^-1,c^-1
in M100a. Converting the finite products back to base q gives

    sum_(k=0..m)(q^-m;q)_k*(a;q)_k
          *(c*q^m/a)^k/((q;q)_k*(c;q)_k)
       =(c/a;q)_m/(c;q)_m.                         (M105a)

The numerator and denominator conversion factors, together with q^-k,
are exactly (c*q^m/a)^k. On the right the ratio of inverted products
is a^-m*product_(i=0..m-1)(a-c*q^i)/(c;q)_m, which is the displayed
Pochhammer quotient. This proves the first form directly from M100a.

For a vertex j define

    V_j(k)=(q^-j;q)_k*(q^(j+1);q)_k/(q;q)_k^2.

The factorial-to-product conversion is
(-1)^k*[j+k]!/([j-k]!*[k]!^2)=v^-k*V_j(k).
Both sides start at1 and have ratio v^-1*(1-q^(k-j))
*(1-q^(j+k+1))/(1-q^(k+1))^2. Hence the two finite transforms are

    sum_(k=0..j)(-1)^k*v^-k*P_k(Lambda_j)/[k]!^2
         =sum q^k*V_j(k)=(-1)^j*q^(j*(j+1)/2)=A_j,
    sum_(h=0..j)(-1)^h*v^h*P_h(Lambda_j)/[h]!^2
         =sum V_j(h)=(-1)^j*q^(-j*(j+1)/2)=B_j.     (M105b)

The first is M100a with m=j,a=q^(j+1),c=q. The second is M105a
with the same parameters, because c*q^j/a=1. In particular A_j*B_j=1.

Bind this to the ACTUAL twelve-source coordinate with both outside
endpoints and the physical coupled middle component. Canceling the
endpoint factorials and color phases in M96 gives

    G_(1,0,1)(s,k,h)=d_s*(-1)^(k+h)*v^(h-k)
                                  *Z_3(s,k,h)/([k]!^2*[h]!^2).

Insert Z_3=sum_(j=0..s)[2j+1]*omega_3(j)*P_k(Lambda_j)*P_h(Lambda_j).
These are finite sums, so exchange their order. For a fixed j the
terms k>j and h>j vanish by the proved support. The remaining k and h
transforms are M105b. Their product is1, and consequently

    sum_(k,h=0..s)G_(1,0,1)(s,k,h)=d_s*Z_3(s,0).    (M105c)

This is an actual contraction of two summation indices from one of the
eight nonzero direct-target coordinates. It assumes neither Ann(S) nor
a recurrence for S, and it does not equate a generic weighted target
coordinate with this unweighted one.

## M106. Polynomially weighted version of that same contraction

The contraction is not restricted to constant weights. Put J=q^j and
a=qJ. For any i>=0 the M101 product argument, now with vertex parameters,
gives

    sum_(k=0..j)q^k*V_j(k)*(a*q^k;q)_i=A_j*r_i(q,J),
    r_i=J^i*(qJ;q)_i*(q^-i/J;q)_i/(q^-i;q)_i.       (M106a)

The denominator exponents are-i,...,-1, all nonzero. The product-shift
proof is valid also for i>j. Expand a polynomial P(K) into the basis
(qJ*K;q)_i by leading-degree subtraction, exactly as in M101. It follows
that sum q^k*V_j(k)*P(q^k)=A_j*L_j(P), with L_j explicitly computed
from r_i. If deg P=t, L_j(P) is a Laurent polynomial in J, with
coefficients in the original coefficient field: the only new divisions
are powers of a=qJ and products1-q^-i, never a function1-J*q^i.

The unweighted transform is

    sum V_j(h)*P(q^h)=P(0)*B_j+A_j*L_j((P-P(0))/K). (M106b)

Therefore a polynomial weight P(K,H) in G_(1,0,1), with coefficients
in Q(q,N), has the completely contracted form

    sum_(k,h=0..s)P(q^k,q^h)*G_(1,0,1)(s,k,h)
       =d_s*sum_(j=0..s)[2j+1]
          *(omega_3(j)*p_3(q,N,q^j)+omega_1(j)*p_1(q,N,q^j)). (M106c)

The Laurent polynomials p_3,p_1 are found by expanding P into K^u*H^w.
For each monomial the k transform is A_j*L_j(K^u). If w=0 its h
transform is B_j, giving p_3. If w>=1 the h transform is
A_j*L_j(H^(w-1)), giving p_1 since
A_j^2=q^(j*(j+1)) and omega_3(j)*A_j^2=omega_1(j).
All transformations are identities of the actual finite sums. This
eliminates two indices for the full polynomial class of this coupled
source coordinate, leaving only explicitly weighted one-index leaves.
Rational poles in this coordinate still require their own coupled
reduction; the scalar endpoint reductions M102/103 cannot simply be
applied to it because its coupled channel changes the label ratios.

## M107. Exact eight-entry target row using only scalar updates

The twelve-source matrices have enough triangular structure to avoid
expanding their ordered matrix products. The direct target never reads
middle-coordinate1. Set Nt=q^t*N. Let u_r=(1,x_r), w_r=(1,y_r) be
the first rows of the ordered outside-leaf color matrices through r steps;
let A_r,B_r be their respective endpoint diagonal products. Initialize
x_0=y_0=0,A_0=B_0=1, and use the exact scalar updates

    x_(t+1)=x_t+cplus(Nt)*A_t, A_(t+1)=dplus(Nt)*A_t,
    y_(t+1)=y_t+cminus(Nt)*B_t, B_(t+1)=dminus(Nt)*B_t,

where cplus,dplus,cminus,dminus are the four off-diagonal/endpoint
entries of M82's Cplus,Cminus. All shifts are in color N, not label K,H.

Allocate the source scalar rho to the middle color matrix. Direct
cancellation in M95/M96 gives

    rho*C_z(2,2)=1,
    rho*C_z(0,2)=b(Nt),
    b(N)=q^4*N^2*(1-q^3*N^2)
                    /((1-q^2*N)*(1-q^2*N*K)*(1-q^2*N*H)).

In particular the weighted middle physical row has cumulative form
(R_r,0,V_r), with R_0=1,V_0=0 and

    R_(t+1)=rho(Nt)*R_t,
    V_(t+1)=rho(Nt)*V_t+b(Nt).                       (M107a)

This follows by multiplying the actual upper-triangular middle matrices;
the last diagonal is1 and the middle-coordinate1 entry remains0. Since
Kronecker factors multiply separately, the EXACT r-shift physical row is

    coordinate(alpha,0,beta): R_r*u_r(alpha)*w_r(beta),
    coordinate(alpha,1,beta): 0,
    coordinate(alpha,2,beta): V_r*u_r(alpha)*w_r(beta). (M107b)

Multiply these by the unchanged b_r from the raw operator and sum r=0..13.
This is exactly the M96 direct common-square row. There is no new source
assumption or approximate coefficient reconstruction. The updates require
only a fixed number of scalar rational operations per color shift instead
of twelve-by-twelve matrix products. The independent matrix implementation
remains available as a transcription reference.

This also identifies the denominator class of the coefficient attached
to G_(1,2,1). Each x_r,y_r has only the distinct simple future-minus poles
K=q^p*N or H=q^p*N,1<=p<=r. In V_r=sum_(t=0..r-1)b(Nt)
*product_(i=t+1..r-1)rho(Ni), every term has only the distinct simple
future-plus poles1-q^p*N*K or1-q^p*N*H,2<=p<=r+1; its numerator is
a polynomial in K,H. The two classes are disjoint over Q(q,N) and after
N=q^s. Thus V_r*x_r*y_r has simple poles in each variable within the
exact classes reduced in M101–M104, with no K,H-coupled denominator.
Its double sum against the actual G_(1,2,1) can be evaluated successively
by those scalar reductions, retaining both explicit last boundaries.

This proves applicability of those reductions to an ENTIRE genuine
direct-target coefficient class, not only its constant moment. The
coefficient-specific reductions of the enormous raw b_r have not yet
been carried out; the other seven nonzero coordinate classes and moving
domains also remain. Neither matrix size nor this scalar factorization
proves an order bound for the complete summed Jones source.

## M108. All four actual middle-endpoint moments factor into one-index sources

The factorization M96e is stronger than a formula for G_(1,2,1).
Define the actual two-component sequences

    fplus_alpha(s,k)=(-1)^k*v^-k*ytilde_+(s,k)_alpha/[k]!^2,
    fminus_beta(s,h)=(-1)^h*v^-h*ytilde_-(s,h)_beta/[h]!^2.

Then, pointwise on supported labels,

    G_(alpha,2,beta)=v^4*(1-q)^2*fplus_alpha*fminus_beta. (M108a)

No coupled channel remains in this coordinate. For the physical component,
insert the defining one-leaf Z and exchange its finite sums. The inner
transform is sum q^k*V_j(k)=A_j from M105b, for BOTH chiralities;
the different endpoint gauges do not change the physical leaf component.
Its phase products are omega_3(j)*A_j=omega_2(j) and
omega_(-3)(j)*A_j=omega_(-4)(j). Hence

    sum fplus_0=Z_2(s,0), sum fminus_0=Z_(-4)(s,0). (M108b)

The plus source even evaluates elementarily. Since

    [2j+1]*v^(2j*(j+1))
       =q/(1-q)*(q^(-(j+1)^2)-q^(-j^2)),

finite telescoping proves

    sum fplus_0=q/(1-q)*(q^(-(s+1)^2)-1).          (M108c)

The endpoint components use the already evaluated color-endpoint moments
M100b/d. Their exact sums, with both color signs canceled, are

    sum fplus_1=-q^(-s^2-3s-2)*(1-qN)^2/(1-q)^2,
    sum fminus_1=-q^(s^2+2s+2)*(1-q^((s+1)^2))/(1-q). (M108d)

For the first multiply F_s(q) by
(-1)^(s+1)*v^(3*(s+1)^2+1)*[s+1]; for the second multiply F_s(1)
by (-1)^(s+1)*v^(-3*(s+1)^2-1)*[s+1]. This verifies both phases
and signs. The two (-1)^s in each product leave the displayed minus.

Thus all four CONSTANT middle-endpoint moments are exactly the products
of M108b/d times v^4*(1-q)^2. The11 product recovers M100f. The other
three use just the single remaining actual Gaussian Z_(-4)(s,0), whose
independent definition already gives

    Z_(-4)(s+1,0)=Z_(-4)(s,0)
                    +q^(2s^2+7s+5)*(1-q^3*N^2)/(1-q).

This is a finite-sum successor identity, not a proposed Jones recurrence.

For polynomial weights the same vertex transform M106 evaluates
sum P(q^k)*fplus_0 as a weighted one-index omega_2 sum, and
sum P(q^h)*fminus_0 as a weighted one-index omega_(-4) sum. Their
Laurent weights in q^j are explicit bounded-degree vertex moments.
The endpoint1 components are evaluated polynomially by M101. Expand a
two-variable polynomial into monomials and use M108a. The entire
polynomial class of ALL FOUR actual middle-endpoint coordinates reduces
to products of these scalar moments. M109 finishes their Laurent reduction.

The triangular label charts for these actual outside vectors are also
explicit, by multiplying their scalar factorial ratios into M82:

    fplus(k+1)=[[q/(1-qK)^2,q^3*K/(1-qK)^2],
                    [0,q*(1-K/N)*(1-q^2*N*K)/(1-qK)^2]]*fplus(k),
    fminus(h+1)=[[q^2*H^2/(1-qH)^2,H/(1-qH)^2],
                    [0,(1-H/N)*(1-q^2*N*H)/(1-qH)^2]]*fminus(h).

These are interior charts. Applying the scalar reductions M102/103
unchanged to their physical components would discard the displayed
endpoint coupling, and is invalid. In particular at the top the actual
plus vector satisfies fplus_0(s,s)=-q^2*N*fplus_1(s,s), while the
minus vector satisfies fminus_0(s,s)=-fminus_1(s,s)/(q^2*N).
These follow either from the single supported leaf summand or the zero
next-label row of the chart. A physical-component pole at the next label
needs a coupled boundary calculation, not multiplication of a zero value
by an undefined scalar profile. This is the remaining rational-weight
issue for the three middle-endpoint coordinates containing a physical leaf.

## M109. Finite Laurent reduction of the actual even Gaussian moments

Here is an explicit complete scalar reduction, to avoid replacing the
contracted leaves with another unspecified summation problem. For fixed
nonzero integer a and integer c define g(j)=q^(a*j^2+c*j), J=q^j.
The exact monomial flux is

    g(j+1)*(qJ)^t-g(j)*J^t
        =g(j)*(q^(a+c+t)*J^(t+2a)-J^t), t in Z.    (M109a)

Consequently any Laurent polynomial R(J) can be reduced to exponents
0,...,|2a|-1 by these profiles. For positive2a, eliminate the highest
exponents with t=degree-2a and then the negative exponents with t equal
that negative degree; every step moves its remaining exponent toward the
stated interval. For negative2a, eliminate high exponents with t equal
that exponent, and negative exponents with t=degree-2a. The coefficients
q^(a+c+t) are units. For an original Laurent polynomial, this terminates
in finitely many steps and gives the explicit identity

    R(J)=sum_(r=0..|2a|-1)c_r*J^r+Dg(P)(J),
    sum_(j=0..s)g(j)*R(q^j)
      =sum_r c_r*sum_(j=0..s)g(j)*q^(r*j)
                           +g(s+1)*P(qN)-P(1).       (M109b)

The boundary on the right is retained in full; g(0)=1. This is finite
reindexing of the monomial fluxes. No independence of the retained
moments, and no minimality of a resulting recurrence, is asserted.

For the plus leaf in M108 take a=-1,c=0 and
R(J)=J^-2*(1-qJ^2)*P(J)/(1-q). This equals omega_2(j)*[2j+1]*P(q^j)
divided by g(j), so it leaves only the TWO Gaussian moments r=0,1.
For the minus leaf take a=2,c=1 and R(J)=(1-qJ^2)*P(J)/(1-q).
It leaves only the FOUR Gaussian moments r=0,1,2,3. Every such moment
has an independently defined finite sum and its immediate color successor
adds q^(a*(s+1)^2+(c+r)*(s+1)). Thus M108's contracted polynomial
classes have explicit finite scalar states and explicit guards/boundaries.
These counts describe these scalar Gaussian reductions; they are NOT
an order bound or a certificate for the complete Jones operator.

## M110. NEW HAND PROOF: every twist-two spectral moment is a pure boundary

M109's two Gaussian residues actually vanish for EVERY spectral polynomial
weight in the twist-two channel. This is a statement about arbitrary
polynomials in Lambda_j, not about finitely sampled values. Define

    Lambda(J)=v^-1*(J^-1-1-q+qJ)/(1-q)^2,
    tau(J)=q^-1/J.

Then Lambda(tau(J))=Lambda(J). For any polynomial P in Lambda let
T(J)=P(Lambda(J)); its Laurent coefficients obey T_-l=q^-l*T_l.
The twist-two summand divided by g(j)=q^-j^2 is

    R(J)=(J^-2-q)*T(J)/(1-q).                       (M110a)

To inspect its M109 residues, use the following two-component linear
map on Laurent monomials. If epsilon is the parity of t, set

    mu(J^t)=q^((t^2-epsilon)/4)*e_epsilon.

All exponents are integers, including negative t. The monomial difference
q^(t-1)*J^(t-2)-J^t maps to zero, since
q^(t-1)*q^(((t-2)^2-epsilon)/4)=q^((t^2-epsilon)/4).
The normal representatives1,J map to e_0,e_1. Thus mu computes exactly
the two remainder coefficients in M109's reduction. For R in M110a,

    (1-q)*mu(R)=q*sum_l T_l*(q^-l-1)*mu(J^l).

Pair l and-l. Their parity agrees and mu(J^-l)=mu(J^l), while
T_-l=q^-l*T_l. The paired coefficient is
T_l*((q^-l-1)+q^-l*(q^l-1))=0; the l=0 coefficient is itself zero.
Hence BOTH remainder coefficients vanish. This proves there is an
explicit finite Laurent profile p_P(J), produced by M109's reduction,
with no residual Gaussian moment, and

    sum_(j=0..s)omega_2(j)*[2j+1]*P(Lambda_j)
       =q^(-(s+1)^2)*p_P(q^(s+1))-p_P(1).          (M110b)

Use P=P_h, the Newton polynomial from M65/M87. This gives a complete
boundary evaluation of the ACTUAL channel Z_2(s,h) for all natural s,h.
The profile has finite Laurent support depending on h and can be built
by polynomial multiplication and the terminating reduction M109. It does
not require a guessed source recurrence or inversion of any channel value.
It includes h>s: the source is zero by support and the displayed two
boundary values then coincide by the same polynomial identity. At h=0
p_P=q/(1-q), recovering M108c. Nonconstant profiles can have a nonzero
bottom value; it must be retained, not silently dropped.

## M111. Actual one-endpoint contractions of the remaining coupled coordinates

For G_(1,0,0), the k weight H_s(k)*Btilde_+(s,k) is
(-1)^(s+1)*v^(3*(s+1)^2+1)*(-1)^k*v^-k/[k]!^2.
Insert the defining coupled Z_3 and use the first M105b transform in k.
Its phase turns omega_3 into omega_2. Multiplying its color scalar by
d_s gives exactly -v^4/[s+1], so

    sum_(k,h=0..s)G_(1,0,0)(s,k,h)
       =-v^4/[s+1]*sum_(h=0..s)H_s(h)*Z_(-3)(s,h)*Z_2(s,h). (M111a)

M110 evaluates the Z_2 factor here entirely at its two endpoints.
This is a reduction of a genuine coupled physical-middle coordinate,
not one of the already decoupled middle-endpoint coordinates.

For G_(0,0,1), the h weight H_s(h)*Btilde_-(s,h) is
(-1)^(s+1)*v^(-3*(s+1)^2-1)*(-1)^h*v^h/[h]!^2.
The second M105b transform turns omega_3 into omega_4. The color scalar
times d_s is -v^(-6*s*(s+2)-4)/[s+1]. Therefore

    sum_(k,h=0..s)G_(0,0,1)(s,k,h)
       =-v^(-6*s*(s+2)-4)/[s+1]
                *sum_(k=0..s)H_s(k)*Z_3(s,k)*Z_4(s,k). (M111b)

Both statements follow by finite-sum exchange and proved transforms.
The remaining one-index expressions still need their actual target weights;
these unweighted identities do not substitute for their rationally weighted
counterparts. Together with M105c they give independent simpler formulas
for all three physical-middle coordinates containing at least one endpoint.
The (0,0,0) coordinate is the original Jones summand and is not redefined.

## M112. Explicit upper-edge bindings for the ACTUAL twelve-component source

The full-row reductions below can retain the current supported top edge,
instead of assigning a value to an undefined chart above it. The upper
bindings are particularly small. At k=s, set a=q^2*N and

    ctop(H)=q^2*N^2/((1-qN)*(1-qN*H)).

The plus leaf has yplus_0=-a*yplus_1, and the middle vector has
zcal_0=ctop(H)*zcal_2, zcal_1=0. Consequently

    G_(alpha,i,beta)(s,s,h)
        =l_alpha*m_i*G_(1,2,beta)(s,s,h),
    l=(-a,1), m=(ctop(H),0,1).                       (M112a)

The first equality comes from the sole supported leaf vertex j=s.
For the middle ratio, cancel that sole vertex against Theta in M89:
Z_3(s,s,h)/Theta=-v^(-3s-3)/([s+1]*[s+h+1]); divide by
c=-delta^2*v^(-s-h-1) and convert the two quantum integers to products.
The result is exactly ctop(H). The next-label middle value is zero by support.

At h=s, the minus leaf has yminus_0=-yminus_1/(q^2*N). By symmetry
zcal_0=ctop(K)*zcal_2. The k-successor Newton factor gives

    zcal_1=qN*(1-N/K)/(1-qN)*zcal_2.

Indeed v*delta^2*[s+k+1]*[s-k]=(1-qNK)*(1-N/K)/(qN), which
multiplies ctop(K). Hence

    G_(alpha,i,beta)(s,k,s)
       =m'_i*l'_beta*G_(alpha,2,1)(s,k,s),
    m'=(ctop(K),qN*(1-N/K)/(1-qN),1),
    l'=(-1/(q^2*N),1).                              (M112b)

All displayed denominators have positive exponents at supported labels.
Thus either top edge requires only TWO actual source coordinates, including
the corner s=0. This is an exact boundary binding, not a rank assertion for
the interior source or an assumed terminal balance.

## M113. Whole-row future-pole removal on the supported interior

The scalar endpoint lemmas do not apply unchanged to physical leaves.
For the full twelve-source use the ACTUAL label matrix M_k from M96.
For any row profile U(K,H), its finite difference on k<s is

    DU(K,H)=U(qK,H)*M_k(K,H)-U(K,H),
    DU*G_s=U(qK,H)*G_s(k+1,h)-U(K,H)*G_s(k,h).     (M113a)

Summing only k=0,...,s-1 avoids evaluating the chart at K=N. If U(1,H)=0,
the entire square obeys the exact identity

    sum_(k=0..s)R(K,H)*G_s(k,h)
      =sum_(k=0..s-1)(R-DU)(K,H)*G_s(k,h)
                          +(R(N,H)+U(N,H))*G_s(s,h). (M113b)

The last source is M112a; the original R(N,H) and U(N,H) are finite
for the future-pole profiles below. The residual row need NOT be finite
at K=N, since that point is excluded from its remaining sum. This is a
way to retain the exact boundary without the invalid0-times-infinity step.
For s=0 the interior is empty and U(1,H)=U(N,H)=0, so the same statement holds.

For a future-plus pole at L_p=1/(q^p*N),p>=3, let r be its row coefficient
in the basis1/(1-K/L_p). Take

    U(K,H)=(1-K)^2*v/(1-q^(p-1)*N*K),
    v=r*M_k(L_p,H)^(-1)/(1-q*L_p)^2.                (M113c)

Its shifted term has principal row coefficient r at L_p; its current
term has only the preceding future-plus pole L_(p-1). This follows by
multiplying DU by1-K/L_p and substituting K=L_p. The inverse exists
and can be computed explicitly, without a guessed linear kernel. Write
D=(1-q^2*N*K)*(1-N/K), T=D/(qN), and retain b,d from M89. In M96,

    M_k=c*(Pplus tensor Ak tensor I2),
    c=-q^2*N*K/(D*(1-qK)^2),
    Pplus^(-1)=[[-K,-q^2*K*N/D],[0,N/D]],
    Ak^(-1)=[[-b/d,-1/d,1/(d*T)],[1,0,0],[0,0,1/T]].

These follow directly by triangular inversion and solving Ak*x=y.
At K=L_p, the divisors D,1-qK,d,T,c are nonzero on h<=s: the new
potential coupled divisor1-qK*H has exponent h-s+1-p<0, while
1-q^2*N*K=1-q^(2-p) is nonzero for p>=3. Thus M113c specializes
at EVERY supported h, not just generic H. The inverse can introduce
future-minus H poles at H=q^(p-1)*N, which remain outside support and
must be kept in subsequent coefficient bookkeeping.

For a future-minus pole P_p=q^p*N,p>=1, use instead

    U(K,H)=-(1-K)^2*r/((1-P_p)^2*(1-K/P_p)).        (M113d)

The current term -U supplies the required principal row coefficient r;
the shifted term lowers its future-minus pole to P_(p-1). At p=1 that
is K=N, where the residual can also have a chart pole. This is allowed
in the INTERIOR formula M113b and is not assigned a spurious upper value.
Both profiles vanish at the bottom and are regular at the current top.
Future-plus removal stops at L_2, where M_k is singular. In one label,
these steps remove all farther future poles while retaining explicit
interior base poles and the supported top row. They can raise pole orders
or introduce future poles in the other label; no termination or dimension
claim for an alternating two-label reduction is inferred here.

This is a concrete matrix reduction for the coupled rational terms of the
actual target, using its verified source charts. The remaining work is to
carry it through on the raw coefficients, reduce the retained classes and
cancel their exact upper/moving contributions. No such cancellation is
assumed in M113.

## M114. Evaluate the ENTIRE direct double-endpoint coefficient class by products

The applicability statement at the end of M107 is now constructive. It
does not need a general-purpose CAS to find partial fractions. For r>=1
and0<=t<r define the proper one-variable function

    v_(r,t)(K)=product_(i=t+2..r)(K-q^i*N)
                        /product_(i=t+2..r+1)(1-q^i*N*K).

Let x_r=phi_(+,r),y_r=phi_(-,r). From the scalar leaf updates, their
explicit u-th summands,1<=u<=r, are

    phi_+,u(K)=c_+,u*product_(i=2..u)(1-q^i*N*K)
                                     /product_(i=1..u)(K-q^i*N),
    c_+,u=(-1)^(u-1)*q^((4-3u^2-5u)/2)*N^(1-3u)
                                      *(1-q^(2u+1)*N^2),
    phi_-,u(K)=c_-,u*K*product_(i=2..u)(1-q^i*N*K)
                                     /product_(i=1..u)(K-q^i*N),
    c_-,u=(-1)^(u-1)*q^((3u^2+u-4)/2)*N^(3u-2)
                                      *(1-q^(2u+1)*N^2).

Sum these over u to get x_r,y_r. The exponents are integers. They
follow by multiplying the endpoint diagonals before the u-th off-diagonal
term, not by interpolation. Each v_(r,t)*phi_+,u has numerator degree
two less than its denominator, and its minus counterpart has degree one
less. Thus BOTH complete products are proper. Their only possible poles
are distinct future-minus P_p=q^p*N,1<=p<=u, and future-plus
L_p=1/(q^p*N),t+2<=p<=r+1, all simple.

For each term let Num(K) be its displayed numerator without its scalar
c. Its complete partial fractions can therefore be computed explicitly:

    at P_p, coefficient of1/(1-K/P_p)
      =c*Num(P_p)/(-P_p*product_(i=1..u,i!=p)(P_p-q^i*N)
                                 *product_(i=t+2..r+1)(1-q^i*N*P_p)),
    at L_p, coefficient of1/(1-K/L_p)
      =c*Num(L_p)/(product_(i=1..u)(L_p-q^i*N)
                             *product_(i=t+2..r+1,i!=p)(1-q^i*N*L_p)).

Sum these coefficients over u. Numerator zeros automatically cancel
poles; no0/0 appears because the one pole factor has already been removed
and all other roots are distinct. These formulas prove the partial fraction
identity: subtracting their simple principal parts leaves a polynomial,
and properness makes that polynomial zero. They use only bounded products,
root evaluations and field arithmetic. All cross-root denominators are
nonzero at N=q^s since their exponents have positive p+i+2s.

Evaluate each resulting scalar moment by M101–M104, retaining the explicit
M102 last flux. Let Mplus(r,t) be sum_(k=0..s)q^k*U_s(k)*v_(r,t)(q^k)
*x_r(q^k), and Mminus(r,t) be sum U_s(h)*v_(r,t)(q^h)*y_r(q^h).
They are now explicit arithmetic expressions in F_s(q),F_s(1),R_s
and the last endpoint value. R_s itself is evaluated from its proved
one-seed recursion M104, not a recurrence assumed for Jones.

Expanding M107a's V_r gives the color coefficient

    c_(r,t)=q^4*(q^t*N)^2*(1-q^3*(q^t*N)^2)/(1-q^2*q^t*N)
        *product_(i=t+1..r-1)
                      (-q^6*(q^i*N)^3*(1-q*q^i*N)/(1-q^2*q^i*N)),
    V_r(K,H)=sum_(t=0..r-1)c_(r,t)*v_(r,t)(K)*v_(r,t)(H).

Using the ACTUAL binding M100e, the complete common-square contribution
of coordinate G_(1,2,1), with any given coefficients b_r, is exactly

    q^-2/N*(1-qN)^2
        *sum_(r=1..13)b_r*sum_(t=0..r-1)c_(r,t)
                                      *Mplus(r,t)*Mminus(r,t). (M114*)

There is no remaining sum of length s in this expression after evaluating
the independently proved scalar states. The bounded product construction
is implemented as endpoint_shift_axis_poles, endpoint_rational_moment and
endpoint_direct_coordinate in the source12 audit. At v=2 and3/2,s<=2,
all78 single-shift contributions r=1,...,13 agreed exactly with summing
the independently built target row against the actual coordinate G_(1,2,1).
This audits the whole coefficient CLASS, not merely a constant weight.
No raw knot coefficient was used for this audit and no annihilation was
tested or claimed. The symbolic formula accepts the unchanged raw b_r;
their operator-specific cancellations with the other seven coordinates
and the moving domains remain the central unfinished proof obligation.

M101–M114 transcription audits also passed144 endpoint polynomial moments,
84 pointwise and24 finite reductions for EACH scalar pole family,12 actual
R_s recursions,144 vertex polynomial moments,128 polynomial contractions
of the two-endpoint coupled coordinate,24 scalar target-row coordinates,
48 middle-endpoint constant moments,120 physical-leaf polynomial contractions,
24 Gaussian Laurent reductions,84 twist-two pure-boundary values,24
single-endpoint coupled contractions,1008 actual supported top bindings,
6912 coordinates of the explicit future-plus chart inverse and24 coupled
interior flux sums. The quantified proofs are the finite-product, residue
and finite-telescoping arguments above; numerical checks only audit their
transcription and include the support endpoints.

## M115. A bounded whole-row normal form in ONE summation label

The full-row pole steps can be finished in the first label without a
generic ansatz. This section does NOT assert an invariant closure under
both labels. Treat H as part of the coefficient field Q(q,N,H).

The actual direct target M107 has only simple future-plus and future-minus
K poles and is bounded at K=infinity. After M113 removes all future-minus
and all future-plus poles farther than L_2, its additional poles come only
from M_k and the displayed profiles. The canceled matrix (1-qK)^2*M_k
has possible poles at K=0,K=N,K=L_2, and no pole at q^-1. Its pole at
K=0 has order at most1, and its poles at N,L_2 have order at most1.
These facts follow by inserting the explicit Pplus,Ak into c from M96;
the factors K^-1,K^-2 there are multiplied by c, whose order at0 is K^2.

For a future profile g=(1-K)^2/(1-K/P), the shifted factor(1-qK)^2
cancels the chart's matching denominator. The new shifted profile pole
can coincide with K=N only at the last future-minus step, giving order
at most2 there. The future-plus p=3 step has its current pole at L_2,
but its shifted pole is L_3, so does not double the chart pole at L_2.
At0 these profiles are regular. Their differences have polynomial part
of degree at most1. Thus after the finite future-pole descent the
remaining row has only poles0,N,L_2, of respective orders at most1,2,1,
and a polynomial part of degree at most1. Coefficients in H may have
additional outside-support poles and higher orders, retained explicitly.

Remove its polynomial part by a second exact step. Direct leading-power
calculation in M96 gives

    M_k(infinity)=diag(0,0,0,0,0,0,0,0,q,q,q,q)=M_inf. (M115a)

For example c~1/(q^2*K^2), Pplus(1,1)~-q^2*K, and
Ak(1,1),Ak(2,2)~-q*K; these give the four q entries. Every other
product tends zero. If a residual row has leading polynomial term K^D*r,
D>=0, set

    v=r*(q^D*M_inf-I)^(-1),
    U_D(K)=K^(D-2)*(1-K)^2*v.                       (M115b)

The inverse is simply diagonal division by-1 in the first eight entries
and q^(D+1)-1 in the last four. All are units over Q(q). The leading
coefficient of DU_D is then exactly r, so subtraction lowers the polynomial
degree. For this actual target only D=1 and D=0 can be needed. The
profile vanishes at K=1, is finite at K=N, and is valid in M113's supported
interior formula. Its shifted factor cancels (1-qK)^2 just as before.
It adds no new future pole; at0 it can raise the order to at most3,
since U_0(qK) has order K^-2 and the canceled matrix at0 has order K^-1.
It leaves the N,L_2 pole orders unchanged.

For sequential reductions initialize the top ledger with the ORIGINAL
R(N,H), then add U(N,H) at every subtraction Rinterior<-Rinterior-DU.
Only the interior sum is reduced after the first step. Never evaluate
the new residual row at K=N: it may have the retained top pole. The
invariant is originalSquare=interiorSum(Rinterior)+topLedger*G_s(s,h),
proved each time by summing M113a over k<s. This distinction is essential
for the pole-order argument and preserves the full supported target.

Therefore the ACTUAL entire direct target, reduced in k while retaining
its exact current upper edge, has a residual row in the fixed span

    K^-1,K^-2,K^-3,(1-K/N)^-1,(1-K/N)^-2,(1-q^2*N*K)^-1

in EACH of its twelve coordinates: at most72 scalar row coefficient slots.
Its polynomial part is gone. All steps are explicit residues, inverses
of the displayed small matrices and leading coefficients; no factor of
the actual Jones sequence has been divided out. On0<=k<s, K=N is
excluded and all remaining basis denominators are units; the omitted
top is bound by M112a and carried by M113b. The s=0 interior is empty.

This is a finite rational-function normal form in ONE variable, with
coefficient field Q(q,N,H). It is NOT the desired target-containing
two-variable closure or an order72 recurrence for Jones. Reducing h can
reintroduce k-future poles through its matrix inverse, and must be
accounted for rather than declaring these72 slots invariant. Carrying
the actual raw coefficient rows through this one-variable normal form,
then closing the second-label classes and exact edge/moving balances,
is still unfinished. This identifies a concrete bounded coefficient
calculation rather than using guessed source vanishing as a premise.

## M116. Compress the retained top ledger and its actual shared corner

For the twelve-entry k-top ledger C from M115, M112a gives its two
actual scalar coefficients without another source expansion:

    edgeBeta=-a*ctop(H)*C_(0,0,beta)-a*C_(0,2,beta)
                 +ctop(H)*C_(1,0,beta)+C_(1,2,beta), beta=0,1.

The complete k-top contribution is sum_beta edgeBeta*G_(1,2,beta)(s,s,h).
Middle-coordinate1 entries drop because their ACTUAL top value is zero,
not because their coefficients were presumed zero. For an h-top ledger,
its two coefficients are sum_i m'_i*(-C_(alpha,i,0)/a+C_(alpha,i,1))
against G_(alpha,2,1)(s,k,s). All these expressions use the exact M112
factors and can be computed by a fixed number of field operations.

If both reductions retain their supported tops, the shared corner must
be accounted for once according to the chosen domain partition. Its
actual twelve-vector has only ONE independent source coordinate: the
two leaf vectors are (-a,1) and (-1/a,1), and the middle vector is
(ctop(N),0,1). The base coordinate is the explicit positive product

    G_(1,2,1)(s,s,s)
       =q^(-s^2-s-2)*(q;q)_(2s+1)^2/(q;q)_s^4.     (M116a)

Indeed the endpoint phases cancel, leaving
v^(4-2s)*(1-q)^2*[2s+1]!^2/[s]!^4. Converting the factorial ratio
contributes v^(2s*(s+2))/(1-q)^2, giving the displayed exponent.
Multiplying this base by ctop(N) recovers the physical corner M97a,
since (-a)*(-1/a)=1. This binds the entire corner ledger to an explicit
source product and keeps the corner signs and double-counting visible.
It is not a claim that any terminal ledger coefficient is zero.

## M117. Requested two-hour review checkpoint: 2026-10-05 08:13UTC

The resumed interval began06:13:04UTC. At the requested end, stop the
manual proof work for user review. The genuine S=H_rec remains UNPROVED.
M90–M93 provide the actual thirteen-seed unfolding; M95–M116 provide
source-only reductions, including a completed evaluation of one full
weighted direct-target coordinate and a bounded one-label normal form.
These do not assert the other seven coordinates or moving domains cancel.
The full raw-coefficient reduction, second-label closure and exact edge/
moving balance are still required. No new Lean proof or version bump.

Checkpoints: d49cee86 (recursive unfolding, actual source/birth identities),
69887b17 (endpoint evaluation and coupled pole steps),69b1614c (one-label
normal form and retained edge ledger). The exact small source audit passed;
its latest output is out/qholo/811_direct_symbolic/manual_source12_audit.json.
It explicitly records annihilation_proved=false and raw_operator_evaluated=false.

The ORIGINAL Mathematica session41701 was confirmed live at08:12UTC,
with no result past4585756-leaf target assembly. Its repository guard
reported786925152 bytes physical footprint, normal pressure and ZERO swap
growth. Leave that user-requested unbounded calculation running under
its original guard. No restart, raised cap or parallel heavy job occurred.
The pause applies to this manual goal work, not to that existing CAS job.

## M118. Resumed 121-minute interval and the next actual obligation

The user resumed the goal on2026-10-05 at09:37:23UTC and requested review
after121 minutes, at11:38:23UTC. The previous checkpoint is progress, not
completion. Git history and the current M114–M117 files were re-read;
the separate maturity milestones remain unchanged. The original Mathematica
session41701 was polled and confirmed live again, with no result.

The next obligation is to apply exact reductions to the WHOLE target and
close the second summation variable. Repeating the thirteen-seed unfolding
does not discharge this. All work stays single threaded, in characteristic
zero, with the original guarded CAS job preserved.

## M119. A spectral moment frame makes the label laws symmetric

Replace the middle coordinate zcal_1 by

    w=zcal_1+lambda(K)*zcal_0,
    lambda(K)=1/(qK)+K-1-1/q.

Since lambda(K)=v*delta^2*Lambda_k, w is exactly the same gauge multiple
of the ACTUAL spectral moment sum X*P_k(X)*P_h(X). It is symmetric in
k,h. This is an invertible triangular change of frame of determinant1
at every supported K, not a new source or a vanishing assumption. Write
G* for the resulting twelve-vector. Its coordinates0 and2 in the middle
are unchanged. The target M107 has zero middle-coordinate1 coefficients,
so its row is unchanged by this transformation.

In this frame the coupled k matrix is

    B_k=[[ -lambda(K),1,0],
         [-(K-1/q)*(H-1/q),H-1/q-1/(qK),1],
         [0,0,(1-q^2*N*K)*(1-N/K)/(qN)]],           (M119a)

and B_h is obtained just by interchanging K,H. For the k calculation,
the new second coefficient is lambda(qK)-b=H-1/q-1/(qK), and
-d-(lambda(qK)-b)*lambda(K)=-(K-1/q)*(H-1/q). These are direct Laurent
expansions of M89. For h use eta=lambda(K)-lambda(H); the same calculation
or the symmetry of the actual moment proves the interchanged formula.

Let J(K)=(K-N)*(1-q^2*N*K), and set

    P(K)=[[-N/J(K),-q^2*N*K/J(K)],[0,1]],
    B(K)=[[q*(1-K)*(1-qK),-q^2*K,0],
          [K*(1-qK)*(1-qH),q*(1+K-qKH),-q^2*K],
          [0,0,q*(1-K/N)*(1-q^2*N*K)]].

Multiplying the unchanged outside-leaf and factorial ratios gives the
especially useful exact full chart

    M*_k(K,H)=(P(K) tensor B(K) tensor I2)/(1-qK)^2. (M119b)

In particular it is REGULAR at K=0, with M*_k(0,H)=q*I12. Its limit
at infinity is zero in the first outside-leaf block and, in the other
block, is the following matrix tensored with I2:

    C_inf=[[1,0,0],[H-1/q,0,0],[0,0,q]].            (M119c)

The h chart is a matrix polynomial of degree at most1 in K. This follows
directly from B_h in M119a: its K dependence is only the two entries of
its second row; all outside-leaf and factorial factors depend on H alone.
That fact is essential to the finite second-label closure below.

The new chart was checked against the original ACTUAL finite source in
384 transported coordinates. Its explicitly canceled K=0 value was
checked in864 coordinates. The proofs are the displayed change of frame
and exact scalar expansions, not these specializations.

## M120. Whole-target first-label reduction now has forty slots

M113's future-pole algorithm applies to M*_k, using the conjugated inverse
at future-plus roots. All its divisors have the same supported guards.
The new charts have no K=0 pole, so the future profiles create none.
They leave a polynomial part of degree at most1, a simple pole at
L=1/(q^2*N), and at most a double pole at N.

Remove the K-linear part K*r by U=(1-K)^2*v/K, with
v=r*(q*M*_k(infinity)-I)^(-1). This inverse exists: its eigenvalues
are-1,q-1,q^2-1. At K=0 the possible pole cancels because
U(qK)*M*_k(0)=v/K+O(1)=U(K)+O(1). Thus this step creates no zero
pole. Keep the constant row; there is no need to force it away and
introduce the artificial K^-2,K^-3 classes of the older frame.

The double-pole coefficient at N lies in the row space of the principal
part of M*_k there. Let a=q^2*N and let b0,b1 be the first two rows of
B(N) in M119b. That row space is spanned, for each beta, by

    D_(j,beta)=(b_j,a*b_j) in the outside-leaf blocks,
    with the indicated fixed beta, j=0,1.           (M120a)

Its dimension is exactly4: b0 has second coordinate-q^2*N and third0,
while b1 has third-q^2*N. These are units. For any row in this space,
its coefficients are extracted without an H-dependent pivot:

    y_beta=-row_(0,2,beta)/(q^2*N),
    x_beta=(row_(0,1,beta)-y_beta*b1_1)/(-q^2*N).

Only the last future-minus profile creates a double pole, and its
coefficient is a row times the chart's principal part. Subsequent
linear-part removal has at most simple poles, so this constraint remains.

The resulting basis has12 constant rows,12 rows divided by1-K/N,
12 rows divided by1-K/L, and the FOUR D_(j,beta)/(1-K/N)^2:
FORTY scalar coefficient slots over Q(q,N,H). The current top ledger is
retained exactly as in M115. In the new frame its middle factors are
(ctop(H),lambda(N)*ctop(H),1), so it still compresses to two actual
coordinates G*_(1,2,beta)(s,s,h).

The full target reduction is implemented in
aj/bench/certificate_811_spectral_normalform.py, not just its denominator
inventory. initial_target constructs the exact partial fractions of all
eight nonzero target coordinates from the fourteen b_r. For the middle0
part, the rho_r numerator cancels every future-minus pole of phi_+;
its future-plus residues are evaluated directly and its constant at infinity
is explicit. For middle2 it uses M114's residues, also including the bare
v_(r,t) case when alpha=0. reduce_target subtracts the actual future
profiles, updates every base-pole coefficient and top flux, and removes
the linear part. Its output is a concrete forty-slot row and two top
coefficients for ANY supplied b_r, hence for the unchanged stored operator.

The subtraction uses a fixed partial fraction decomposition of
C(K)=(1-qK)^2*M*_k(K):

    C=C0+C1*K+C2*K^2+CN/(1-K/N)+CL/(1-K/L).

Here CN,CL follow by evaluating P's two residues times B, C2=q^2*M_inf,
C0=qI-CN-CL, and C1=C'(0)-CN/N-CL/L. For a future profile with
R its current pole and T=R/q, expand C/(1-K/T), using
K/(1-K/T)=T/(1-K/T)-T and
K^2/(1-K/T)=T^2/(1-K/T)-T^2-TK. For distinct A,T,
1/((1-K/A)*(1-K/T))=T/(T-A)/(1-K/A)-A/(T-A)/(1-K/T).
If T=N, the N term is instead its explicit double pole. Subtract the
known division of (1-K)^2/(1-K/R). This is the complete arithmetic in
profile_difference; it requires no rational-function search or CAS.

## M121. The forty moments and two top values CLOSE under the second label

Define Psi(s,h) to contain the forty ACTUAL moments obtained by summing
M120's basis rows against G*(s,k,h), k=0,...,s-1, followed by the two
values G*_(1,2,beta)(s,s,h). Empty first-label sums are zero when s=0.
Write the h chart as A(H)+K*B(H), as proved in M119. Then, for h<s,

    Psi(s,h+1)=M42(q,N,H)*Psi(s,h).                 (M121a)

Every entry of M42 is explicitly constructed, as follows.

For a constant basis row e_j, its shifted row is e_j*A+K*e_j*B.
Apply the linear-profile step of M120. Its remainder is in the constant,
simple-N and simple-L blocks; its upper flux compresses to the last two
coordinates. For a simple pole at R=N or L, multiplication uses
K/(1-K/R)=R/(1-K/R)-R, giving constant row-R*e_j*B and pole row
e_j*(A+R*B). No boundary correction is needed for this algebraic step.

For a double-N row D_j(H), the shifted row has double coefficient
D_j(qH)*(A+N*B) and simple-N coefficient-N*D_j(qH)*B. The double
coefficient is in the SAME four-dimensional row space. This is an
identity of rational matrices, not an inference from source independence:
the label compatibility from M89, transported through the invertible
gauge, gives

    Res_N(M*_k(K,qH))*M*_h(N,H)
      =M*_h(qN,H)*Res_N(M*_k(K,H)).

The h chart is polynomial in K, so taking this residue is valid. M120a
spans the residue row space and its fixed-unit pivots give the four
coefficients directly. Finally the two top coordinates use their actual
outside-leaf chart

    [[q^2*H^2,H],[0,(1-H/N)*(1-q^2*N*H)]]/(1-qH)^2.

This completes an explicit42-by42 matrix over Q(q,N,H). In particular,
it avoids the previous possible cycle of alternately removing k-future
and h-future poles: the second-label action is applied to the forty
integrated moments and does not require an inverse h chart in K.

moment_h_closure implements exactly these rows. Against independently
constructed finite source sums, all504 coordinates at v=2,3/2 and
1<=s<=3,h<s agree. Initial whole-row reductions and their four-dimensional
highest-pole bindings also passed exact rational checks. These are
transcription audits; the all-index proof is finite reindexing, the
displayed rational partial fractions and matrix compatibility.

This is a closure in the SECOND SUMMATION LABEL h. It is not yet a color
recurrence for Jones, and it does not assert that the particular b_r give
a zero sum. It reduces that remaining problem to a single-index exact
certificate using an explicit closed source, rather than an unspecified
two-variable source closure.

## M122. Exact determinant of the closed second-label matrix and its guards

The matrix M42 is generically invertible, with the explicit determinant

    det M42=-q^38*N^3*H^42*(1-qNH)^4*(H-qN)^4
              /((1-q^2*N*H)^5*(H-N)^7*(1-qH)^62).  (M122a)

Here is a derivation, to avoid relying on sampled rank. Order its blocks
as the36 constant/simple-pole moments, the four double moments and the
two top values. Its determinant is the product of those three diagonal
block determinants. Let M*_h(K)=A+KB and

    gamma=q^12*N^2*H^12/((1-q^2*N*H)^2*(H-N)^2*(1-qH)^20).

The Kronecker factors in the actual h chart give
det(A+KB)=gamma*(1-qHK)^4. The derivative B has rank4: write B=UV
with V's middle row (-(H-1/q),1,0), and U supported on the middle1
outputs. Then V*A^(-1)*U=-qH*I4. The Schur complement of the two
simple-pole blocks in the36 block therefore reduces to a4-by4 determinant.

For completeness its simplification uses J=q*M_inf-I and V*J^(-1)=-V.
Let Z=A^(-1)*U. The middle part of Z is
-q^2*H^2/(1-qH)*(1,lambda(H),0)^T. Direct multiplication of B(K)
from M119 gives

    V*C(K)*Z=-q^2*H*(1-qHK)*P(K) tensor I2.

After substituting C's constant, derivative and two residues from M120,
the small Schur matrix is (1-qH)^2*I4. The cancellation uses
P'(0)=Res_N(P)/N+Res_L(P)/L, since P has no polynomial part of positive
degree. Thus the36 block determinant is

    det A * det(A+NB) * det(A+LB) * (1-qH)^8.

For the four-double block, the induced middle-plane determinant is
(1-qH)*(1-q^2*N*H)/(q^2*H^2). One way to see this is to quotient the
three-dimensional middle h chart by its actual top kernel vector
(1,lambda(N),1/ctop(H)); its first-coordinate multiplier is
lambda(N)-lambda(H). Dividing the middle determinant by that multiplier
and including the outside-leaf factor gives double-block determinant
q^4*N^2*H^4/((H-N)^2*(1-qH)^6). The top2 block determinant is
q^2*H^2*(1-H/N)*(1-q^2*N*H)/(1-qH)^4. Multiplying and simplifying
gives M122a. Two exact rational determinant evaluations of all42 rows
agree with this formula; the factor derivation supplies the identity.

In particular at a future-plus root H=1/(q^p*N),p>=3, every factor in
M122a is a unit after N=q^s,s>=0. Its potential zero1-qNH becomes
1-q^(1-p), and H-qN cannot vanish since p+1+2s>0. Its pole factors
are also nonzero because p>=3. Thus future-plus pole elimination in this
closed single-index system has an independently proved inverse and
all-index guards. No annihilation of the candidate is used.

## M123. Translate the source reductions into the ACTUAL recursive comparison

The user's clarification on2026-10-05 is important: the new source formulas
were still stated for the local operator action. M90–M93 already unfolded
the thirteen-seed H_rec, but the substitution of M119–M122 into that global
comparison had not been written explicitly. This section supplies it.

Keep L(n)=S(n)=J(n+1), as in M30. The proposed faster formula is the
INDEPENDENTLY DEFINED H_rec of M90, whose only Jones inputs are S(0),...,S(12).
Its explicit value is the path sum M91a or the matrix product M91b. Thus
the target is L(n)-H_rec(n)=0; it is not a redefinition of H_rec using
thirteen later, independently evaluated Jones values.

Step1. For a base color s, put b_13(s)=1 and define the actual local error

    delta_s=sum_(r=0..13)b_r(s)*S(s+r)=Delta(s+13).

This uses source formulas for every S(s+r). It is not assumed zero. By
M92, the difference between the source and the recursively defined formula is

    L(n)-H_rec(n)=sum_(s=0..n-13) K(n,s+13)*delta_s, n>=13. (M123a)

Here K is precisely the descending-path coefficient defined in M92;
K(n,n)=1. For n<13 the difference is zero by the seed definition. Formula
M123a follows by substitution and strong induction, without Ann(S).

Step2. Translate EACH delta_s into the actual channel source. Write
g_t(k,h)=G*(t,k,h)_(0,0,0). Then S(t)=sum_(k,h=0..t)g_t(k,h).
Let R_s(K,H) be the eight-entry common-square row M107/M120, formed with
the coefficients b_r(s), all evaluated at the SAME original base s. Define
the disjoint, still explicitly retained moving-domain contribution

    B_s=sum_(r=1..13)b_r(s)*[
          sum_(k=s+1..s+r) sum_(h=0..s+r) g_(s+r)(k,h)
        + sum_(k=0..s) sum_(h=s+1..s+r) g_(s+r)(k,h)].

The two rectangles do not overlap. Actual color transport on k,h<=s gives

    delta_s=sum_(k,h=0..s) R_s(q^k,q^h)*G*(s,k,h)+B_s. (M123b)

The first term contains the old square; B_s contains EVERY added index,
including the new-new corner exactly once. This is an equality of explicit
finite sums; no boundary vanishing is assumed.

Step3. Apply the completed first-label reduction M120 at each fixed h.
Let t_s(H) be its forty normal coefficients followed by its TWO compressed
top coefficients, in exactly the order of Psi in M121. The finite difference
profiles vanish at k=0; their upper values and the original k=s value are
included in these two top coefficients. Consequently

    delta_s=sum_(h=0..s)t_s(q^h)*Psi(s,h)+B_s.       (M123c)

Substitute this exact formula into Step1:

    L(n)-H_rec(n)=sum_(s=0..n-13) K(n,s+13)*
          [sum_(h=0..s)t_s(q^h)*Psi(s,h)+B_s].       (M123d)

This is the requested translation of the new reductions into a comparison
with the actual recursively defined formula. It uses only the independent
source definition, the stored operator coefficients, and thirteen seeds.

Step4. M121–M122 provide an explicit way to manipulate the inner h sum:
Psi(s,h+1)=M42(q,q^s,q^h)*Psi(s,h), with the stated guards. This relation is
proved from the SOURCE, not from the guessed recurrence. To finish via local
cancellation, a row V_s(H) must give the actual t_s(H) as a finite difference
V_s(qH)M42(H)-V_s(H), with all remaining terms and B_s accounted for. The
last shift may require treating h=s separately, since M121 is stated for
h<s. Alternatively one can evaluate the complete weighted sum M123d
directly. Neither cancellation has yet been proved.

In particular, setting the bracket in M123d to zero without proving it
would simply assume the desired result. M123d is an explicit REDUCTION of
L-H_rec, not a claim that it vanishes. The unbounded Mathematica job still
acts on delta_s (up to nonzero normalization), not on an unfolded H_rec;
this documentation change does not change or restart that job.

## M124. Complete moving-domain assembly into the SAME forty-two states

M123 left B_s as explicit rectangles. It can now be absorbed into the same
forty-two states without introducing a new unknown sequence. This is a finite
source identity for arbitrary b_0,...,b_13, not an annihilation claim.

First the spectral-frame color matrix also has a short product formula.
Let C_r(N,K,H) take G*(s,k,h) to G*(s+r,k,h) on k,h<=s. In M107's
scalar updates keep the two outside triangular products and replace the
middle block by

    [[rho_r,0,V_r],[0,rho_r,W_r],[0,0,1]].

Start rho_0=1,V_0=W_0=0. At step t, with N_t=q^t*N, use the same rho
and birth B as M107, and set

    rho_(t+1)=rho*rho_t,
    V_(t+1)=rho*V_t+B,
    W_(t+1)=rho*W_t+lambda(q*N_t)*B.              (M124a)

Indeed the old shifted middle birth, plus lambda(K) times its zero-th
birth, is lambda(q*N_t)*B. This follows from the new endpoint's spectral
value. Thus there is no new pole at K=0. This proves spectral_color by
induction on r; the scalar loops are bounded by13 for this application.

Now partition the square of color s+r into four DISJOINT rectangles:
old k,h<=s; right k>s,h<=s; top k<=s,h>s; corner k>s,h>s.
Let A[u] be the ordered product of u k-shifts at color s+r, beginning
at k=s. Let B[v] be the ordered product of v h-shifts at that color,
beginning at h=s; its K argument is retained. Products multiply the
earliest shift on the right. Every intermediate label stays at most s+r.

For the right rectangle, the base k-top vector is F(N,H) times the two
values (G*_(1,2,0),G*_(1,2,1))(s,s,h), where F is the12-by2 matrix from
M116/M120. Its exact row coefficient is

    R_r(H)=sum_(u=1..r)e0*A[u](H)*C_r(N,N,H)*F(N,H). (M124b)

This proves right_strip_coefficients. Add b_r*R_r to the last two
coordinates of t_s(H). No k-sum remains in this rectangle.

For the top rectangle, the exact row against G*(s,k,s) is

    P_r(K)=sum_(v=1..r)e0*B[v](K)*C_r(N,K,N).       (M124c)

Each h-shift is linear in K by M119. Evaluate the sum of ordered products
by Horner's rule; it is a polynomial row of degree at most r BEFORE the
color matrix is applied. Its outside plus index is still0. The scalar
color formulas M124a give only the existing future-minus and future-plus
simple poles, together with a finite polynomial part. Multiplying a
polynomial p(K) by1/(1-K/R) uses

    p(K)/(1-K/R)=p(R)/(1-K/R)-R*(p(K)-p(R))/(K-R).

Thus top_strip_packet constructs its exact partial fractions using
synthetic division, without interpolation or expansion of Jones values.

Extend M120's polynomial reduction to a term K^d*r, d>=2, by the profile
U=(1-K)^2*K^(d-2)*v. Its leading difference is
K^d*v*(q^d*M_k(infinity)-I). This matrix is invertible: its eigenvalues
are-1,q^d-1,q^(d+1)-1. The only new rational terms are simple poles at
N,L; no new future poles or zero poles occur. Descend in d. The d=1
step is precisely M120. The upper flux is N^(d-2)*(1-N)^2*v; at the
lower endpoint it is zero. Therefore the ENTIRE top rectangle reduces
to an explicit row E_r of length42 against Psi(s,s). This proves
reduce_polynomial_packet and normal_coefficients for this application.

For the corner, the base source G*(s,s,s) is Gamma_s times the known
rank-one vector from M116. First apply C_r(N,N,N), then u k-shifts,
then v h-shifts at the resulting K=q^u*N; sum e0 of these vectors for
1<=u,v<=r. This gives a scalar c_r with corner=c_r*Gamma_s. Since
Gamma_s=Psi(s,s)_41 (zero-based), add b_r*c_r to E's last coordinate.
This proves corner_coefficient. No old source is evaluated above its
support: all added shifts occur AFTER moving to the larger color.

The completed formulas are consequently

    T_s(H)=t_s(H)+sum_(r=1..13)b_r(s)*(0,...,0,R_r(H)),
    E_s=sum_(r=1..13)b_r(s)*(E_r+c_r*e41),
    delta_s=sum_(h=0..s)T_s(q^h)*Psi(s,h)+E_s*Psi(s,s). (M124d)

Equivalently the final h=s term has row T_s(N)+E_s, and the remaining
h-sum ends at s-1. This last form fits M121's proven range h<s exactly.
All row recipes are implemented in whole_target_rows. The formula is
valid at s=0 as well: the first forty moments are empty sums, while
the two supported top values and corner formulas remain defined.

Substituting into M123a gives the ACTUAL recursive-formula comparison

    L(n)-H_rec(n)=sum_(s=0..n-13)K(n,s+13)*[
        sum_(h=0..s-1)T_s(q^h)*Psi(s,h)
        +(T_s(q^s)+E_s)*Psi(s,s)].                 (M124e)

The missing step is evaluation of this expression at the raw operator's
coefficients. Its vanishing is not inferred from the assembly.

Independent exact source checks at v=2,3/2, s=0,1,2 and r=1,2,3 verified
1008 color-transport coordinates,36 right rectangles,18 corners,36 top
source rows and18 complete top reductions. The general first-label
partial-fraction audit also now includes order13. These are bounded
transcription audits, not a finite-color proof of annihilation. The
all-index derivation is the ordered source transport, disjoint partition,
synthetic division and finite differences written above.

## M125. Explicit inverse of the forty-two-state shift without large elimination

The inverse needed for future-plus reduction can be implemented using
three12-by12 Kronecker inverses and blocks of size4 and2. This avoids
generic42-by42 symbolic Gaussian elimination and its expression growth.

Write the regular h chart as

    M_h(K,H)=I2 tensor D(K,H) tensor Pminus(H)/(1-qH)^2,
    D=[[ (1-H)*(1-qH), -qH, 0],
       [ H*(1-qH)*(1-qK)/q, 1+H-qHK, -qH],
       [0,0,(1-H/N)*(1-q^2*N*H)]],
    Pminus=[[-q^2*N*H^2/Jh,-N*H/Jh],[0,1]],
    Jh=(H-N)*(1-q^2*N*H).

The leading2-by2 determinant of D is (1-qH)*(1-qHK). Invert this
block and its final diagonal entry; invert the triangular Pminus directly.
This proves the formula implemented in spectral_h_inverse. It uses only
the displayed factors, so its evaluation at K=0,N,L is guarded at every
future-plus H=1/(q^p*N), p>=3, where L=1/(q^2*N).

Let M_h(K)=A+KB, and let C',CN,CL denote the first-label chart data from
M120, with C' the derivative at K=0. Set

    dN=CN/(qN), dL=CL/(qL), d0=C'/q+2I-dN-dL,
    A_N=A+NB, A_L=A+LB,
    T=d0+N*dN*A_N^-1*B+L*dL*A_L^-1*B,
    S=A+B*T.

The36-by36 core of M42 is

    [[A+B*d0, B*dN, B*dL],[-NB,A_N,0],[-LB,0,A_L]].

For row right-hand sides (r0,rN,rL), block substitution gives

    x0=(r0+N*rN*A_N^-1*B+L*rL*A_L^-1*B)*S^-1,
    xN=(rN-x0*B*dN)*A_N^-1,
    xL=(rL-x0*B*dL)*A_L^-1.                       (M125a)

The small Schur identity of M122 gives the particularly short inverse

    S^-1=A^-1-A^-1*B*T*A^-1/(1-qH)^2.             (M125b)

Here are the scalar cancellations behind that identity. Factor B=UV with
V's middle row (1/q-H,1,0), and let Z=A^-1*U. Then VZ=-qH*I4 and
A_R^-1*U=Z/(1-qHR). M122 gives

    V*C(K)*Z=-q^2*H*(1-qHK)*P(K) tensor I2.

Taking its derivative at0 and its two principal coefficients yields

    V*T*Z=-qH*P'(0)+q^2*H^2*I-2qH*I
             +qH*Res_N(P)/N+qH*Res_L(P)/L
           =((1-qH)^2-1)*I4.

The last equality uses P'(0)=Res_N(P)/N+Res_L(P)/L. Multiplying out
(A+UVT) times M125b now gives I: the remaining U,V,T term cancels by
this displayed4-dimensional scalar identity. Thus M125b is a rational
matrix identity, not an inference from the determinant alone.

Finally the four-double block only maps to itself and the36 core; solve
it first, using its4-by4 adjugate and the nonzero determinant in M122.
Subtract its contribution from the core right-hand side and use M125a.
The last two coordinates use their triangular2-by2 block after subtracting
the core's upper-edge contribution. This is moment_h_inverse_row. Direct
exact checks of the three Kronecker inverses and the full42-coordinate
inverse at two rational parameter triples pass. No raw target vanishing
was assumed or tested by these inverse checks.

## M126. A compact exact representation of the second-label matrix

For the next coefficient calculation use C42(H)=(1-qH)^2*M42(H).
There are THREE possible finite poles, not just the two inherited from
the interior h chart:

    N, L2=1/(q^2*N), L1=1/(q*N).

The first two come from Pminus. The third is present in the retained
upper-edge contribution, because ctop(H) contains1/(1-qNH). It is in
the last two columns only. Omitting this pole would lose part of the
actual formula difference. All three roots are distinct after N=q^s,
s>=0, and L1 and L2 are outside the supported h interval.

Each pole is at most simple. To see this directly, the assembly in M121
is LINEAR in the two coefficients A,B of the h pencil. Its other factors
are polynomial in H except for ctop(H), whose only denominator is L1.
The denominator of A and B, after clearing(1-qH)^2, is
(H-N)*(1-q^2*N*H); it has distinct simple roots. At N and L2 the
top compression is regular; at L1 the pencil is regular. Hence these
factors do not produce any repeated pole.

The polynomial part has degree at most4. Indeed the cleared pencil
grows at most as H^2. The first-label chart's polynomial/residue matrices
grow at most linearly in H, so the36 core grows at most as H^3. For the
four-double block, multiplying its defining row D_j(qH) adds at most one
degree, and extracting its coefficients with M120's unit pivots adds
at most one more. Thus this block grows at most as H^4. The last two
columns and the two-by-two edge block have no greater growth. Subtracting
simple principal parts does not increase this degree bound.

This supplies an exact, fixed-size reconstruction over Q(q,N): compute
the THREE principal coefficient matrices directly, subtract them, and
evaluate the polynomial remainder at H=-1,-2,-3,-4,-5. The degree-four
Lagrange formula then gives its five coefficient matrices. Here q and N
remain indeterminates; this is not specialization of q or finite-field
reconstruction. Its correctness is the proved pole/degree bound.

For the N residue substitute into the cleared pencil the leaf matrix
[[q^2*N^2/(1-q^2*N^2),N/(1-q^2*N^2)],[0,0]]. For the L2 residue use
the leaf matrix [[-q^2*N*L2^2/(L2-N),-N*L2/(L2-N)],[0,0]]. Run the
same linear assembly, with zero standalone edge block, at the respective
root. For the L1 residue only the upper-edge compression survives:
replace(ctop,lambda(N)*ctop,1) by

    q^2*N^2/(1-qN)*(1,lambda(N),0)

at H=L1, retaining the same outside-leaf factors. Set all but the last
two columns to zero. This proves the explicit residue recipes.

moment_h_parts implements this formula. The helper assembly is shared
with the actual source closure, and h_cleared_pencil explicitly cancels
its removable H=0 singularity. Exact reconstruction checks at H=0,2/3,5/7
for two independent rational(q,N) pairs pass. In those checks the degree4
coefficient vanishes and only four entries have degree3; the rigorous
bound used by the reconstruction remains4, so it does not depend on that
observation. The L1 residue is nonzero in both checks. No raw-operator
cancellation has yet been checked by this representation change.

## M127. The remaining polynomial reduction has an explicit triangular inverse

The conservative degree4 bound in M126 can be sharpened by direct source
algebra. This also identifies the order in which to remove polynomial
terms, without a new rational-solution search.

First consider the four-double diagonal block. Put a=q^2*N and use the
two rows b0,b1(H) of B(N,H) from M120. Direct multiplication by the middle
h chart D(N,H) gives

    b0*D(N,H)=(1-H)*(1-qH)*b0-qH*b1(H),
    b1(qH)*D(N,H)=H*(1-qH)*(1-a)/q*b0
                         +(1+H-aH)*b1(H).          (M127a)

To verify these without any matrix independence assumption, compare the
third coordinate first: it gives the coefficients -qH and1+H-aH.
Subtract those multiples of b1(H); the second coordinate then gives the
displayed coefficients of b0, since b0's second entry is the unit -q^2*N.
The first coordinates agree by expansion of(1-H)*(1-qH). Thus the double
block is exactly

    [[(1-H)*(1-qH),-qH],
     [H*(1-qH)*(1-a)/q,1+H-aH]] tensor Pminus(H)/(1-qH)^2.

Its limit at infinity is

    [[1/q,0],[-(1-a)/q^2,0]] tensor I2.             (M127b)

In particular it satisfies X*(X-I/q)=0. Its determinant also reproduces
the double-block determinant in M122 directly.

The36 core's limit X exists. Its middle0 rows are their own coordinate
times1/q; its middle2 rows are their own coordinate times1; each middle1
row is a linear combination ONLY of middle0 coordinates. To check that
no positive power of H survives in this block, use the elementary row
identity, with V=(1/q-H,1,0),

    V*B(K,H)=((1-qH)*(1-qK),q,-q^2*K).             (M127c)

The derivative of the h pencil is a multiple of e1*V with scalar of
order1/H. M127c reduces every product with the first-label residue or
derivative matrices to a bounded expression at infinity. The stated
row pattern follows from the same formula and the limit of D(K,H).
It implies X*(X-I/q)*(X-I)=0. The two-edge block has limit I2.

The only cubic term of C42 is in the double-to-core block. That block
is -N*D_j(qH)*B_h. Its scalar factor is
N*qH*b_j(qH)_1 times V tensor Pminus. For j=0 it has degree at most2;
for j=1 its degree3 part is q^4*N^2*H^3 times the middle0 row, with
outside-leaf weights(1,a). In zero-based42 coordinates, the only cubic
entries are

    (38,12),(39,13): q^4*N^2,
    (38,18),(39,19): q^6*N^3.                     (M127d)

The core-to-edge block has degree at most2: its extra ctop decays as1/H.
The remaining blocks were bounded above. Thus the degree4 coefficient
is identically zero, and M127d is the complete degree3 coefficient.

For a polynomial row H^d*r, d>=2, use U=H^(d-2)*(1-H)^2*v. Its leading
coefficient within any diagonal block is v*(q^d*X-I). These are invertible:
the eigenvalues of X are among0,1/q,1 and d>=2. Explicitly, on the double
block the inverse is -I+q^d*X/(q^(d-1)-1); on the edge block it is
I/(q^d-1). On the36 core form the polynomial projectors

    P_a=X*(X-I)/((1/q)*(1/q-1)),
    P_1=X*(X-I/q)/(1-1/q).

Then the inverse is

    -I + q^(d-1)/(q^(d-1)-1)*P_a + q^d/(q^d-1)*P_1. (M127e)

Multiplying by q^d*X-I and using X*(X-I/q)*(X-I)=0 proves this formula.
Remove the double-block polynomial terms first, then the core terms,
then the edge terms. M127d can increase the core degree during the first
phase, but no later phase recreates an earlier block. Each phase descends
in degree. The final polynomial degree is at most1; the degree1 resonance
is retained, not divided by zero or assumed to vanish.

## M128. Exact second-label pole removal and its contribution to L-H_rec

Let an explicit row R(H) against Psi(s,h), regular at H=N, have only
future-minus and future-plus poles, the two plus base poles from M126,
and a polynomial part. A pole at N can appear during the reduction.
For a current pole R0 and multiplicity m, take

    U(H)=(1-H)^2*v/(1-H/R0)^m,
    DU(H)=U(qH)*M42(H)-U(H).

The first term is v*C42(H)/(1-H/T)^m with T=R0/q. Its partial fractions
are completely explicit. A polynomial monomial is expanded by
H=T*(1-z), z=1-H/T; expand(1-z)^j*z^-m by the binomial theorem. For a
base pole A different from T, use

    1/((1-H/A)*(1-H/T)^m)
      =1/(1-A/T)^m/(1-H/A)
       +sum_(j=1..m) [(-T/A)^(m-j)/(1-T/A)^(m-j+1)]/(1-H/T)^j.

Multiplication by the common denominator proves the identity, or expand
1/(1-T/A+(T/A)z) through degree m-1 and retain its exact remainder.
When A=T the product is simply(1-H/T)^(-m-1). Apply the monomial rule
also to subtract(1-H)^2*v/(1-H/R0)^m. This accounts for every coefficient;
there is no uncomputed polynomial or endpoint remainder.

At R0=q^p*N, p>=1, the coefficient of the highest CURRENT pole is
-(1-R0)^2*v. Choose v accordingly and descend first in m, then in p.
The shifted pole is q^(p-1)*N, so it moves toward the base pole N.
At a future-plus target T=1/(q^p*N), p>=3, set R0=qT and choose
v=r*C42(T)^-1, using M125. Descend in m and p. All its inverses have
the already proved guards. Only the last minus step can increase the
pole order at N, because it coincides with a base pole of C42.

After these steps apply M127's polynomial reduction. The result Rred has
only base poles at N,L1,L2 and degree at most1. For the actual target's
pole bounds in the next section, the N pole has order at most3 and each
plus base pole is simple. No claim of completeness or vanishing is
inferred just from reaching this finite set of terms.

All profiles used here vanish at H=1, and their denominators are nonzero
at H=N. Apply the reductions on h=0,...,s-1 only. Finite reindexing and
M121 give

    sum_(h=0..s-1) DU(q^h)*Psi(s,h)=U(N)*Psi(s,s).

Consequently, when R=T_s of M124 and the profiles are U_j, the exact
formula comparison is

    delta_s=sum_(h=0..s-1)Rred_s(q^h)*Psi(s,h)
       +[T_s(N)+E_s+sum_j U_j(N)]*Psi(s,s).        (M128a)

Substituting M128a into M123a is an explicit formula for L(n)-H_rec(n)
using the reduced single sums and their retained upper values. A proof
that the right side vanishes must still use the PARTICULAR stored b_r;
these identities apply to arbitrary b_r and cannot themselves imply it.

certificate_811_second_reduction.py implements these exact formulas.
Its synthetic characteristic-zero tests include a double future-minus
pole, a future-plus pole, polynomial degree4 in every block, and all
endpoint contributions. At two independent rational(q,N) pairs,252
coordinate checks verify the pointwise difference identity and upper
row accounting. These tests include no Jones-window or raw-operator
vanishing test; the proof is the binomial identities, block inverses and
finite telescoping above.

## M129. An exact finite reconstruction of the ACTUAL target row in H

The source reductions now give a constructive expression T_s(H), not
merely a proposed certificate denominator. Its H dependence can be
reconstructed exactly over the coefficient field Q(q,N). This provides
a finite input to the complete second-label reduction in M128.

For a supplied operator of order r, every coordinate of T_s(H) has poles
only at

    P_p=q^p*N, 1<=p<=r, with order at most2,
    L_p=1/(q^p*N), 1<=p<=r+1, with order at most1.   (M129a)

Proof of this inventory: the initial color row M107 has only simple
future poles in H. The middle0 factor phi_minus(H)*axis(H) has its
future-minus factors canceled by the numerator of axis; the middle2
factor has the stated distinct simple future-minus and future-plus poles.
The first-label future-minus reductions multiply by matrices polynomial
in H and create no new H pole. Each first-label future-plus inverse,
at K=1/(q^p*N), has its only H denominator1-qKH. This is the simple
factor at H=P_(p-1). Each such p is used once, so at most one extra
power is introduced at each existing future-minus root. The final
first-label polynomial reduction and double-pole extraction are polynomial
in H. Its top compression adds the single pole at L1. Finally the right
rectangles use the color matrix, followed by matrices polynomial in H;
their original top compression has only L1. This proves M129a for the
ENTIRE row including the moving right rectangles.

The growth of T_s(H) at infinity is at most H^(2r+2). Here is a deliberately
uniform bound, without inferring a degree from samples. The initial row
and its first-label partial-fraction coefficients are bounded at H infinity.
There are r first-label minus steps, each increasing growth by at most1.
There are at most r-1 first-label plus steps. Each inverse at fixed K is
bounded at H infinity: its only H-dependent entries are ratios of linear
polynomials, or inverses of a linear polynomial. Each subsequent difference
increases growth by at most1. The final linear-profile inverse is at most
linear in H, and multiplication by the first-label chart data adds at most
one further power. Extracting the four double coefficients adds at most
one more power. Thus the bound is r+(r-1)+2+1=2r+2 for r>=1. For r=0
the original constant row and top compression are already bounded.
The right rectangles grow at most as H^r, since their initial colored
top is bounded and each of the r label shifts is linear in H.

Consequently set the KNOWN polynomial

    D_r(H)=product_(p=1..r)(1-H/P_p)^2
              *product_(p=1..r+1)(1-H/L_p).

It has degree3r+1, and D_r(H)*T_s(H) is a polynomial row of degree at
most5r+3. Its exact values at the5r+4 distinct points H=-1,-2,...,-(5r+4)
therefore determine it. All these evaluations are in Q(q,N), with q,N
still symbolic. At r=13 this requires69 evaluations and has numerator
degree at most68. These are evaluations of a KNOWN rational source row
in its summation-label variable, not finite Jones windows and not an
attempt to infer a recurrence from sampled colors.

The implementation uses Newton forward differences with x=-H-1. Its
basis update is binomial(x,j+1)=binomial(x,j)*(-1-H/(j+1)). To extract a
double pole at P, divide the numerator by the other denominator factors
as a rational function f(H). Its principal coefficients are f(P) and
-P*f'(P), because H-P=-P*(1-H/P). At a simple root the coefficient is
just f(P). Ordinary polynomial division gives the polynomial part.
All operations are exact; no rational reconstruction or guessed degree
is involved in this H step.

target_packet in certificate_811_second_reduction.py implements the
recipe. The H-dependent row and the H-independent moving-endpoint row
are now evaluated separately, avoiding recomputing the endpoint in all69
node evaluations. Exact small checks at orders0,1,2 verify the reconstructed
row at additional H values. The whole derivation holds at order13, but
the actual raw coefficient run is still pending; no cancellation is claimed.

The prepared guarded entry point is
aj/bench/certificate_811_exact_target_projection.py. It pins the unchanged
operator SHA, specializes q,N to exact rationals for a first concrete
projection, reconstructs its H-rational row, applies M128, and saves the
remainder, every profile, and the endpoint. This first run is explicitly
NOT an all-parameter proof. It can show which actual coefficients and
source relations remain to be dealt with. The unbounded Mathematica run
still owns the one shared computation lane. The user has been asked whether
to replace it with this concrete run; no termination or second heavy job
has been issued while that choice is pending.

## M130. The actual upper endpoint compresses from forty-two to nine quantities

At h=s define X_alpha(k)=G*_(alpha,2,1)(s,k,s), alpha=0,1, and
Gamma_s=X_1(s). Put a=q^2*N and c=q^2*N^2/(1-qN). M112 in the spectral
frame reads

    G*_(alpha,i,beta)(s,k,s)=X_alpha(k)*m_i(K)*l_beta,
    m=(c/(1-qNK),lambda(N)*c/(1-qNK),1),
    l=(-1/a,1).                                    (M130a)

The new middle entry follows from the sole supported spectral vertex j=s:
its spectral moment is lambda(N) times the zero-th moment. Equivalently,
add lambda(K)*ctop(K) to the old middle1 entry in M112b; the result is
lambda(N)*ctop(K). This is an identity of the ACTUAL supported source.

For each alpha retain the four sums on k=0,...,s-1 with weights
1, 1/(1-K/N), 1/(1-qNK), 1/(1-q^2*NK). Together with Gamma_s these
are nine quantities. Constant, simple-N and simple-L2 rows of Psi reduce
to them by M130a and the ordinary partial fractions of two distinct
simple poles. In particular for R=N or L2 and L1=1/(qN),

    1/((1-K/R)*(1-K/L1))
      =1/(1-R/L1)/(1-K/R)+1/(1-L1/R)/(1-K/L1).

For the four double rows use their actual middle vectors. At H=N,

    b0 dot m(K)=0,
    b1(N) dot m(K)=-q^3*N^3*(1-K/N)/(1-qNK).       (M130b)

The first identity is q(1-N)(1-qN)-q^2*N*lambda(N)=0. For the second,
the coefficient of c/(1-qNK) before subtracting q^2*N is
(1-qN)*(1-qN^2)/N; substitution gives the displayed factor. Thus the
first two double moments are ZERO at h=s. The other two lose one factor
1-K/N and reduce to simple-N and simple-L1 moments of X_0+a*X_1.
Finally Psi_40=-Gamma_s/a and Psi_41=Gamma_s. This proves the complete
42-by9 restriction matrix in endpoint_restriction_matrix.

This is a boundary relation, not a relation falsely imposed on all h.
Its independent source checks cover all336 coordinates at v=2,3/2 and
s=0,1,2,3, including the empty interior at s=0.

## M131. HAND EVALUATION: all regular top moments and the old residual R_s

Six of the eight sums in M130 can themselves be evaluated. Let

    P_s=(q;q)_(2s+1)/(q;q)_s^2,
    Z_s=q^(s*(s+2))*P_s,
    V_s=Z_s*W_+(s),
    A=qN, a=q^2*N, Gamma_s=q^(-s*(s+1)-2)*P_s^2.

Here W_+ is the independently proved birth sum M98, with the explicit
unfolded formula M99. This Z_s notation is LOCAL to M131; it is not
the signed monomial called Z_s in M104.

First derive a general Cauchy transform from M36, with
V_j(k)=(q^-j;q)_k*(q^(j+1);q)_k/(q;q)_k^2 and
A_j=(-1)^j*q^(j*(j+1)/2):

    sum_(k=0..j) q^k*V_j(k)/(1-z*q^k)
       =A_j*(z*q^-j;q)_j/(z;q)_(j+1).             (M131a)

One proof is precisely M36's cleared-denominator proof, with its
independent parameter rewritten as z. At z=q^(t+1), t>=j, conversion
of the quantum factorials gives
v^(t+1)/delta*K_t(j)=A_j*(q;q)_t^2/((q;q)_(t-j)*(q;q)_(t+j+1)),
which is the displayed product. The rational identity itself does not
require t to be an integer. In particular at t=j it equals A_j/P_j.

The actual top coordinate has the form

    X_0(k)=C_s*(-1)^k*v^-k*Z_3(s,k)/[k]!^2,
    C_s=-q^(s*(s+2))*(1-q)*P_s.                  (M131b)

This follows by inserting Btilde_-(s,s) in M96e; all signs combine to-1.
Its quantum expression before conversion is
-v^(-3s(s+2))*(1-q)^2*[2s+1]!/[s]!^2. Thus the conversion to C_s has
no untracked framing factor.

For the UNWEIGHTED full sum over k=0,...,s, M105 transforms Z_3 into
Z_2, and M110 at the constant polynomial gives

    sum X_0(k)=(q^((s+1)^2)-1)*P_s=q*Z_s-P_s.     (M131c)

For the L1 weight use
v^-k/(1-q^(s+1+k))=v^(s+1)/(delta*[s+k+1]). M97–M98 then give

    sum X_0(k)/(1-qNK)=-Z_s*W_+(s)=-V_s.          (M131d)

For the L2 weight replace s in this transform parameter by s+1. The
source sum over j still stops at s. Complete it to B_3(s+1) and subtract
its single j=s+1 term. The exact result is

    sum X_0(k)/(1-aK)
      =-Z_s*W_+(s+1)+(1-A)/(q^3*N^2*(1+A))
      =-(1-A)^2/(q^3*N^2)*V_s-Z_s/(q^2*N^2)
                           +(1-A)/(q^3*N^2*(1+A)). (M131e)

For explicit verification of the removed term, its quantum expression is
C_s*v^(s+2)/delta*v^(3(s+1)(s+2))*[s+1]!^2/[2s+2]!.
Cancel [2s+1]! and [s]!^2 using M131b before conversion. It is exactly
-(1-A)/(q^3*N^2*(1+A)); subtraction therefore has the plus sign in M131e.
The second equality uses the PROVED birth recurrence M98c.

For X_1 use M100e at h=s:

    X_1(k)=Cend_s*q^k*U_s(k),
    Cend_s=q^(-s-2)*(1-A)^2*U_s(s),
    U_s(s)=(-1)^s*q^(-s*(s+1)/2)*P_s/(1-A).

M100b gives the unweighted sum, while M105 at j=s gives the L1 sum:

    sum X_1(k)=(1-A)^2/(q^2*N*(1-q))*P_s,
    sum X_1(k)/(1-qNK)=P_s/(q^2*N).               (M131f)

For L2 use the exact product relation

    U_s(k)=(K-A)/(1-A)*V_(s+1)(k).

It holds on the old support. At k=s+1 its right side is zero, so the
sum can be extended by one term. Divide
(K-A)/(1-aK)=-1/a+(1/a-A)/(1-aK), and apply M105 and M131a at j=s+1.
The prefactor simplifies to
Cend_s*A_(s+1)/(1-A)=-P_s/q, and
P_(s+1)/P_s=(1+A)*(1-q*A^2)/(1-A). Therefore

    sum X_1(k)/(1-aK)
       =[P_s-(1-A)/(1+A)]/(q^3*N).               (M131g)

To convert all six FULL sums to M130's interior sums, subtract their
single k=s values. These are X_0(s)=-a*Gamma_s and X_1(s)=Gamma_s,
with the respective weight evaluated at K=N. No limiting value or
singular evaluation is needed for any of these six weights.

Consequently every42-row endpoint is now an explicit linear combination
over Q(q,N) of just

    Y0_N, Y1_N, P_s, Z_s, V_s, Gamma_s, 1,         (M131h)

where Yalpha_N is the one remaining interior sum with weight1/(1-K/N).
endpoint_evaluated_row implements that seven-entry coefficient vector.
The two singular moments remain explicit sums; they have not been set
to zero or evaluated at their missing top index. Independent checks of
the seven-entry binding verify all336 original endpoint coordinates.

There is also a new closed evaluation of the old M103 residual R_s.
M103b relates it to the weighted sum in M131g. Write
z_s=(-1)^s*q^(-s*(s+1)/2), so U_s(s)=z_s*P_s/(1-A). Substitution of
M131g and M100d cancels the signed inverse monomial, leaving

    R_s=z_s*[1/(1-A)-q^((s+1)^2)/((1+A)*P_s)].     (M131i)

This evaluates R_s by products. M104's source-derived recurrence remains
correct, but its separate recursive evaluation is no longer necessary.
The implementation endpoint_residual_product is checked against the
original defining finite sum. This also makes the scalar endpoint class
in M114 a genuine product evaluation, without that former auxiliary sum.
None of these source evaluations assumes the target annihilation identity.

## M132. Evaluate the two remaining singular top moments by a finite part

The two sums Yalpha_N in M131 stop at k=s-1; their apparent singular
top is omitted. They can be evaluated from the Cauchy transform M131a
without assigning a value to that omitted term.

Write H_m=sum_(j=1..m)1/(1-q^j), H_0=0, and h_s=2H_s-H_(2s+1).
Here H_m is a finite q-harmonic sum, distinct from the recursive Jones
formula H_rec. Let

    T_s=q^(s*(s+3))*P_s/(q;q)_s^2
        *sum_(j=0..s-1)(1-q^(2j+1))*q^(-2j^2-3j)
                          *(q;q)_(s+j)*(q;q)_(s-j-1),
    T_0=0.                                         (M132a)

Every factorial index in this sum is nonnegative. This is a single
explicit q-hypergeometric sum, with no channel nesting or Jones values.
The two exact evaluations are

    Y1_N=Gamma_s*(1+h_s)+N*P_s/q,
    Y0_N=T_s-a*Gamma_s*h_s-a*Gamma_s/(1-qN^2).       (M132b)

To prove the first, keep an independent parameter z and use
U_s(k)=(K-A)*V_(s+1)(k)/(1-A), A=qN, as in M131. If
C_j(z)=sum K*V_j(k)/(1-zK), the full Cauchy transform of X_1 is

    Cend_s/(1-A)*[(1/z-A)*C_(s+1)(z)-A_(s+1)/z].

The k=s+1 term is zero, so it is exactly the transform of the actual
top source through k=s. At z0=1/N its pole is Gamma_s/(1-zN).
Remove that term and take the regular value. For
g(z)=(1-zN)*C_(s+1)(z), the product M131a gives

    g'(z0)/(N*g(z0))
      =sum_(m=s+1..2s+1)1/(1-q^m)
         -sum_(m=1..s)1/(1-q^m)+q/(1-q).

This is obtained by logarithmically differentiating each finite linear
factor; no derivative of a sequence in a natural index is involved.
In the finite part of(1/z-A)*g(z)/(1-zN), differentiate1/z as well.
The resulting coefficient of Gamma_s is
1/(1-q)-g'(z0)/(N*g(z0))=1+h_s. The regular final term contributes
N*P_s/q because Cend_s*A_(s+1)/(1-A)=-P_s/q. This proves Y1_N.

For X_0, interchange its finite vertex sum with C_j(z). Terms j<s
are regular at z0. Product conversion in M131a gives, for0<=j<s,

    C_j(1/N)=(-1)^(j+1)*q^(s-j*(j+1)/2)
                     *(q;q)_(s+j)*(q;q)_(s-j-1)/(q;q)_s^2.

Multiply by C_s*[2j+1]*omega_3(j) from M131b; the two signs cancel,
and the power is q^(s*(s+3)-2j^2-3j). Their sum is precisely T_s.
The sole remaining vertex j=s has pole X_0(s)/(1-zN), with
X_0(s)=-a*Gamma_s. Its logarithmic derivative now has no j=s+1 term,
and equals N*(H_(2s)-2H_s). The finite part contributes
a*Gamma_s*(H_(2s)-2H_s). Since
H_(2s)-2H_s=-h_s-1/(1-qN^2), this proves the second formula.

Thus the ENTIRE forty-two-state upper endpoint has an explicit row on

    T_s, Gamma_s*h_s, P_s, Z_s, V_s, Gamma_s, 1.     (M132c)

For a row (u,v,p,z,w,g,c) on the basis M131h, the new row is

    (u, v-a*u, p+v*N/q, z, w, g+v-a*u/(1-qN^2), c).

endpoint_explicit_row implements this exact transformation. All seven
scalar sequences in M132c now have product or one-index-sum definitions;
none refers back to J or to the guessed recurrence. This is not a claim
that they are linearly independent. Vanishing of their seven coefficients
would suffice to kill this boundary, but has not been checked for Ahat.
Exact source audits at v=2,3/2 and s=0,...,4 check all420 coordinates.

For completeness, one attempted further summation of T_s is recorded.
After removing1-qJ^2 from its summand, its interior j-ratio is
q^-5*J^-4*(1-qNJ)/(1-N/(qJ)), valid for j<s-1. A trial profile
p(J)=J^m*(J-N) cancels that denominator after shifting; its difference
has powers m-3,m-2,m,m+1. The small individual choices m=0,...,3 do
not directly give1-qJ^2. No absence of a more general telescope is
inferred. T_s remains the explicit sum M132a; its value is never assumed
zero or replaced by a guessed recurrence.


Execution update at09:56UTC: the exact target projection has now been
QUEUED through the default repository guard, session63863, token
e7bbc192-6030-4afc-872d-8e7697370d29. The guard reports waiting_for_single_lane;
the actual arithmetic has not started. It may begin if the original CAS
releases the lane. This does not terminate or interrupt Mathematica. The
question about stopping the old unbounded job is still pending. If this
queued job is still unstarted at the requested review pause, cancel the
waiting job rather than letting new goal work start after the pause.

## M133. A finite sufficient certificate for the remaining single sum

M128 has reduced the actual local error to
sum_(h=0..s-1)Rred_s(q^h)*Psi(s,h)+Ered_s*Psi(s,s).
The remaining certificate can be sought in the explicit family

    U(H)=(H-1)*u+[1/(1-qNH)-1/(1-qN)]*v,           (M133a)

with constant rows u,v of length42 over Q(q,N). This is a sufficient
family, not a proved complete search space. It allows a simple pole at
L1 and only a first-order zero at the lower endpoint, unlike the earlier
profiles' imposed second-order zero. In every case U(1)=0 and U(N) is
defined at all natural source colors.

Write C=C42(H), A=qN, a=q^2*N. Direct cancellation gives

    DU=u*Du+v*Dv,
    Du=(1-H)*I-C/(1-qH),
    Dv=[1/(1-A)-1/(1-AH)]*I
                  -A*C/[(1-A)*(1-qH)*(1-aH)].      (M133b)

This follows by substituting qH in M133a and multiplying by
M42=C/(1-qH)^2. The single guaranteed zero qH-1 cancels one factor
1-qH. No zero of an actual source component is used in this identity.

The equations to finish are the actual rational-row identity
Rred=u*Du+v*Dv and the seven upper equations

    endpoint_explicit_row(Ered+U(N))=0.             (M133c)

If they hold over Q(q,N) with their color-specialization guards proved,
finite telescoping makes delta_s=0 for all s. M123 then proves
L(n)=H_rec(n) for every n. In particular the upper equations are part
of the certificate, not an omitted boundary obligation.

This is an explicit finite linear system in84 scalar unknowns. To check
the row identity, multiply by the common denominator

    (1-H/N)^3*(1-qNH)*(1-q^2*NH)^2*(1-qH).

It has degree7. Rred has polynomial degree at most1, N pole order at
most3 and simple L1,L2 poles. Du has polynomial degree at most2 and
Dv at most1; their poles are covered by the same denominator. Thus
every cleared coordinate of Rred-u*Du-v*Dv is a polynomial of degree
at most9. Checking at H=-1,...,-10 is EXACTLY sufficient over Q(q,N).
This yields420 scalar equations, followed by the seven upper equations.
These evaluations are justified by the proved rational-function bound;
they are not samples of the original sequence.

The initial small solver certificate_811_short_finish.py used incremental exact
echelon elimination, retains every overdetermined equation, then checks
the returned solution by independent substitution and the actual upper
map. Before solving, that initial version rejected this family if Rred had a nonzero double
or triple N pole: Du and Dv have only a simple N pole, so that family
cannot remove those terms. Such rejection does NOT disprove annihilation;
further actual-source relations or a different certificate can be needed.
M136 below supplies four such source relations and replaces this raw row
test with a strictly more permissive, still exact quotient test.

The exact target pilot saves its full projection before attempting this
finish, so a stopped computation does not lose completed reductions.
At a rational(q,N) pilot, even a successful short finish proves only the
H identity at that parameter pair. It does not satisfy the required
all-parameter identity or all-color denominator guards. Those remain
explicit obligations before any Ann or L=H_rec claim.

Three small solver cases check consistency, free variables and a late
inconsistent equation. At two rational parameter pairs,168 coordinates
check M133b against the direct shifted-profile definition. No actual
operator solve has run yet; the queued guarded job is still waiting.

## M134. Reuse the existing Lean guard theorem after an actual certificate lands

Source inspection found that the needed polynomial specialization argument
is already implemented: Ore.specializeQ_ne_zero in
lean/JonesRec/Ore/BoundedKernelWindow.lean proves that a nonzero polynomial
in q,N remains nonzero after N=q^s when s exceeds its q-degree. This is
an algebraic theorem without a sequence-recurrence assumption. The later
recurrence theorems in that file are not needed here. Likewise
Holonomic.DominantExponentTailGuard supplies a sparse leading-term
certificate from any explicitly checked first index. No new Lean file
or build is required for this manual step.

For clarity, there is an even smaller finite set to inspect once the
actual certificate denominator is known. Clear Laurent powers and take
a nonzero combined monomial c*q^i0*N^j0 of a nonzero denominator D(q,N).
If D(q,q^s)=0 as a polynomial, its q^(i0+s*j0) coefficient must cancel
with at least one OTHER support monomial c'*q^i*N^j. Hence

    i0+s*j0=i+s*j,
    s=(i-i0)/(j0-j),                               (M134a)

where j!=j0 and s is a nonnegative integer. There are finitely many such
candidates, at most one per other monomial. Checking the full specialized
polynomial at those candidates gives the exact exceptional set. Outside
it the selected monomial survives. Choosing maximal j0 and then maximal
i0 within that j0 also proves that every candidate lies below the q-width
of the support. Products of known denominator factors can be checked
factor by factor, without expanding the product.

This addresses only denominator guards of a certificate that has actually
been produced and checked. If an exceptional color remains, it must be
handled by another valid certificate or direct source identity there;
clearing a denominator that becomes the zero polynomial does not prove
anything at that color. Neither this guard theorem nor the finite candidate
set is a substitute for the still-missing Ahat coefficient cancellation.

The queued pilot now keeps primitive INTEGER coefficients at its rational
parameter pair, recording their exact nonzero scale relative to the raw
operator. This avoids propagating one huge common monic denominator through
all row arithmetic. Dividing its resulting identity by the final primitive
coefficient restores the monic comparison used in M123. The output retains
both normalizations and hashes all participating producer files. Progress
is reported during the69 H evaluations, and the projection is saved before
the optional84-unknown short finish starts.

## M135. HAND PROOF: the last endpoint sum has an explicit color update

M132 left one sum T_s whose two factorial endpoints both depended on s.
It too admits an exact finite primitive. This closes the color evolution
of all seven independently defined endpoint quantities, without a Jones
recurrence premise. It does not yet cancel their actual target coefficients.

Write F_m=(q;q)_m, N=q^s, J=q^j, and separate the prefactor in M132:

    f_s(j)=q^(-2j^2-3j)*F_(s+j)*F_(s-j-1),  0<=j<s,
    S_s=sum_(j=0..s-1)(1-q^(2j+1))*f_s(j),
    T_s=A_s*S_s,  A_s=q^(s*(s+3))*P_s/F_s^2.     (M135a)

Here S_s is only this local auxiliary sum, not the Jones sequence S(s).
On the old support, direct multiplication of the two added factors gives

    f_(s+1)(j)/f_s(j)=(1-qNJ)*(1-N/J).

For j<s-1 the label ratio is
f_s(j+1)/f_s(j)=q^-4*J^-3*(1-qNJ)/(qJ-N). Choose the explicit multiplier

    p_s(J)=-q^2*N*J^2*(J-N).

Then its finite difference, divided by f_s(j), is

    q^-4*J^-3*(1-qNJ)*p_s(qJ)/(qJ-N)-p_s(J)
       =-N/J+qN^2-q^2*N^2*J^2+q^2*N*J^3
       =(1-qJ^2)*[(1-qNJ)*(1-N/J)-1].            (M135b)

The cancellation of the two terms linear in J is the useful identity.
To include the upper endpoint, do NOT use the undefined f_s(s). Cancel
the factor (1-q^(s-j)) in p_s(J)*f_s(j) before forming its endpoint:

    B_s(j)=-q^(s+2-2j^2)*F_(s+j)*F_(s-j), 0<=j<=s.

Every factorial index here is nonnegative. For j<s this is exactly
p_s(q^j)*f_s(j), and the canceled form is also defined at j=s. Substituting
the factorial products directly now proves, for EVERY 0<=j<s,

    (1-q^(2j+1))*(f_(s+1)(j)-f_s(j))
                              =B_s(j+1)-B_s(j). (M135c)

Sum M135c and add the single new j=s term of S_(s+1). The three endpoint
contributions are

    B_s(s)=-q^(s+2-2s^2)*F_(2s),
    -B_s(0)=q^(s+2)*F_s^2,
    (1-q^(2s+1))*f_(s+1)(s)
             =q^(-2s^2-3s)*(1-q^(2s+1))^2*F_(2s).

The first and third combine by (1-x)^2-x^2=1-2x. Consequently

    S_(s+1)-S_s=q^(s+2)*F_s^2
             +q^(-2s^2-3s)*(1-2q^(2s+1))*F_(2s). (M135d)

At s=0 the telescoping sum is empty and the same formula gives
S_1=(1-q)^2, so no initial case is discarded. Multiplying by A_(s+1),
and using F_(2s)=P_s*F_s^2/(1-qN^2), yields a compact update. Put

    cP=(1+qN)*(1-q^3*N^2)/(1-qN),
    aT=q^4*N^2*cP/(1-qN)^2,
    cG=cP^2/(q^2*N^2),
    dh=2/(1-qN)-1/(1-q^2*N^2)-1/(1-q^3*N^2).

Then the actual M132 sum obeys

    T_(s+1)=aT*[T_s+q^2*N^2*Z_s
                  +q^2*N*(1-2qN^2)/(1-qN^2)*Gamma_s]. (M135e)

The remaining six endpoint updates follow from their products, M98c,
and the two newly added terms in the harmonic sum:

    (Gamma*h)_(s+1)=cG*[(Gamma*h)_s+dh*Gamma_s],
    P_(s+1)=cP*P_s,
    Z_(s+1)=q^3*N^2*cP*Z_s,
    V_(s+1)=cP*[(1-qN)^2*V_s+q*Z_s],
    Gamma_(s+1)=cG*Gamma_s,  1_(s+1)=1.            (M135f)

Their initial column, in the order of M132c, is

    (0, -(1-q)/q^2, 1-q, 1-q, 1-q, (1-q)^2/q^2, 1).

All displayed denominators remain nonzero after N=q^s for every natural s:
apart from powers of q,N they are 1-q^m with positive m. Thus this is a
fully source-derived seven-dimensional color system, with no exceptional
initial colors and no Ann assumption. It can evaluate every endpoint
without its nested sums and can be used when seeking an exact map from
the source evolution to the thirteen-seed formula. It is NOT such a map
by itself; the interior and the stored target coefficients remain to close.

The implementation is endpoint_color_matrix / endpoint_recursive_values
in certificate_811_second_reduction.py. Bounded exact transcription checks
verified63 local/telescoped identities at q=1/4,4/9,2 and294 endpoint
coordinates against the independent product/sum definitions through s=7.
These checks audit the formulas; M135b--M135f give their all-index proof.
The actual raw-coefficient projection still awaits the shared computation
lane. No new Lean, Jones-color check, finite-field run, or version bump.

## M136. Four exact source relations for the final comparison

The forty-two moments Psi are not independent. Four concrete relations
follow from first-label primitives that were not used in M120. These
relations strengthen the actual target check; they are not inferred from
finite samples or assumed because the source has a certain dimension.

Write C(K)=(1-qK)^2*M_k(K)=P(K) tensor B(K,H) tensor I2,
and keep the chart data CN,CL,M_inf from M120. At K=1/q the first
column of B is zero, and its nonzero columns are

    ( -q, q+1-qH, 0 )^T,
    ( 0, -q, -(1-qN)^2/N )^T.

Consequently the explicit row

    w(H)=(1+1/q-H, 1, -qN/(1-qN)^2)

satisfies w(H)*B(1/q,H)=0. For alpha,beta in {0,1}, let
u=e_alpha tensor w tensor e_beta. Then u*C(1/q)=0, regardless of
the invertible outside P factor. Take the first-label primitive

    U(K)=(1-K)/K*u.

It is regular at every actual K=q^k, including the two endpoints;
U(1)=0. Its finite difference is

    DU(K)=u*C(K)/(qK*(1-qK))-u/K+u.              (M136a)

The apparent pole at K=0 cancels because C(0)=qI; the apparent pole
at K=1/q cancels by the displayed null row. Only the two simple poles
N and L=1/(q^2*N) remain. Its constant at infinity is u*(I-M_inf).
Computing each principal coefficient gives the exact rational identity

    DU(K)=u*(I-M_inf)
        +[u*CN/(qN*(1-qN))]/(1-K/N)
        +[u*CL/(qL*(1-qL))]/(1-K/L).             (M136b)

Sum only over k=0,...,s-1, where the source shift law is already proved.
The finite difference sums to U(N)*G*(s,s,h); its lower value is zero.
Thus the following FORTY-TWO-entry row annihilates the actual Psi(s,h):

    C_(alpha,beta)(H)=( u*(I-M_inf),
          u*CN/(qN*(1-qN)), u*CL/(qL*(1-qL)),
          0,0,0,0, -compress_top((1-N)/N*u) ).   (M136c)

This is valid for 0<=h<=s, including s=0, when the interior is empty
and (1-N)/N=0. Every denominator is guarded by q being formal and the
positive exponents in 1-q^m. In particular no actual summand is evaluated
at the chart's K=0 or K=1/q: those evaluations prove a rational identity.

The four rows have respective unit pivots at zero-based coordinates
2,3,8,9 and zeros at the other three pivots. For any coefficient row r,
the explicit projection

    pi_H(r)=r-sum_(alpha,beta)r[pivot_(alpha,beta)]*C_(alpha,beta)(H)

therefore preserves its value on Psi(s,h) while clearing those coordinates.
This does not claim that the remaining38 coordinates are independent.
At H=N each of the four rows also maps to the ZERO seven-entry endpoint
row in M132; there is no new or omitted upper-boundary contribution.

For the final M133 certificate it now suffices that

    pi_H(Rred-u*Du-v*Dv)=0,
    endpoint_explicit_row(Ered+U(N))=0.           (M136d)

If the first identity holds, its unprojected error is the explicit linear
combination of the four zero rows, with coefficients equal to its four
pivot entries. Thus it really vanishes on the source. Finite telescoping
and the second identity then give delta_s=0, and hence L=H_rec by M123.
This is a conditional finishing criterion; its actual coefficients still
need to be calculated and the identities proved over Q(q,N).

The exact finite check has a modest new degree bound. Every C row has
polynomial growth at most H and only a simple pole at H=1/(qN). To see
the first claim without guessing, at R=N or L its middle residue row is

    w(H)*B(R,H)=((1-qR)*(q+1-qR-qH), q*(1-qR), -q^2*R),

because B's last diagonal term vanishes there. Its top compression is
bounded at H infinity and has only the stated simple pole. Thus multiplying
the M133 common denominator by one additional (1-qNH) clears the projected
identity. The new denominator has degree8, the projected rational row
grows at most as H^3, and the numerator has degree at most11. Twelve
distinct H values suffice exactly over Q(q,N). Removing the four zero
columns gives12*38+7=463 scalar equations in the same84 unknowns.

The implementation now uses that projection. Its early obstruction check
projects the TRIPLE N-pole coefficient at H=N, where pi is regular. It
does not reject a raw double coefficient: its projection also receives
a derivative contribution from any triple coefficient. All overdetermined
equations and the final independent substitutions remain checked. A
rational(q,N) pilot remains only a pilot, not an all-parameter proof.

Bounded audits verified192 rational identity coordinates at independent
K values,80 relations against the actual finite source at two rational v
values and s=0,...,3, and32 zero endpoint rows. These audits check the
transcription; the finite primitive M136a--c proves the source relation.
No claim that the actual raw target passes M136d has yet been made.

These four relations also form an invariant subspace for the h shift.
This is useful if subsequent arithmetic works directly with38 coordinates.
Let Crel be the4-by42 matrix of the rows in M136c, and let Pminus be the
two-by-two leaf matrix from M125. The exact transport is

    Crel(qH)*M42(H)=(I2 tensor Pminus(H))*Crel(H). (M136e)

Here is the underlying small identity. With D(K,H) as in M125,

    w(qH)*D(1,H)=(1-qH)^2*w(H).

Its middle coordinate is (1-qH)^2. Its first coordinate factors as
(1-qH)*[1+1/q-(q+2)H+qH^2]=(1-qH)^2*(1+1/q-H).
The last uses
(1-H/N)*(1-q^2*NH)-(1-qH)^2=-H*(1-qN)^2/N,
whose product with w's last coordinate is qH, canceling D's -qH.

For the finite-difference derivation write M_h(K)=A+KB. Transporting
the primitive at qH gives

    (1-K)/K*u(qH)*M_h(K)
      =(1-K)/K*u(qH)*A+(1-K)*u(qH)*B.

The linear-profile reduction of the second term subtracts the primitive
-(1-K)^2/K*u(qH)*B, leaving (1-K)/K*u(qH)*(A+B).
Its coefficient is u(qH)*M_h(1), which by the small identity above equals
the appropriate Pminus combination of the four original u rows. Source
flatness commutes this h transport with the k difference. The exact upper
fluxes are included in M42's construction, so their transformation is the
same combination as well. This proves M136e by the same normal-form
construction, without assuming independence of any source quantities.
An additional336 exact coordinate checks agree with this transfer formula.

## M137. Include the two quadratic directions forced by the displayed matrix

There is one specific reason the purely linear polynomial part of M133's
primitive family can be too restrictive. In C42(H) the four cubic entries
are, for beta=0,1,

    C3[38+beta,12+beta]=q^4*N^2,
    C3[38+beta,18+beta]=q^6*N^3.

All other cubic entries vanish, as proved in M127. Define the two rows

    W_beta=e_(12+beta)+q^2*N*e_(18+beta).

The simple-N block in M121 gives W_beta*C3=0 and W_beta*C2=q*W_beta:
both selected middle-zero coordinates have limiting h multiplier1/q,
and these simple-pole rows have no upper-edge component. This also
follows by inserting the displayed pencil in M121's simple-pole rule.

For the linear primitive U0=(H-1)*e_(38+beta), the H^2 coefficient of
DU0 is q^3*N^2*W_beta: the shifted multiplier contributes qH and
M42=C42/(1-qH)^2 contributes H*C3/q^2. On the other hand, take

    U2=(H-1)^2*W_beta.

Its exact difference, including all lower terms, is simply

    DU2=W_beta*C42(H)-(H-1)^2*W_beta,             (M137a)

because (qH-1)^2 cancels the denominator of M42. The H^2 coefficient
is (q-1)*W_beta. Hence the explicit combined primitive

    (H-1)*e_(38+beta)
          -q^3*N^2/(q-1)*(H-1)^2*W_beta

has no quadratic contribution from this coupling. This exhibits an
actual cancellation mechanism missing from the initial linear family;
it is not an inference from a sampled rank.

The checker now permits BOTH new quadratic rows, with independent
coefficients t0,t1. Thus it retains every previous candidate and adds
the displayed cancellation mechanism. The final primitive family is

    U(H)=(H-1)*u+[1/(1-qNH)-1/(1-qN)]*v
                    +(H-1)^2*(t0*W0+t1*W1).     (M137b)

It has86 unknowns. Its lower endpoint is still zero, and its upper
contribution is augmented by (N-1)^2*(t0*W0+t1*W1). Formula M137a
has only the original three simple poles and polynomial degree at most2.
After M136's projection the same degree11 numerator bound therefore
holds: the checker still uses456 scalar equations at12 H values plus
the seven upper conditions. This is a stronger sufficient family, not
a completeness theorem for arbitrary rational certificates.

Bounded exact audits verified336 new profile coordinates and both
leading-coefficient identities at two rational parameter pairs. The
saved certificate will retain t0,t1 along with u,v. No solve using the
actual Ahat coefficients has yet run. The queued driver now records its
producer hashes at startup, with a separate check for any later change,
rather than attributing a running calculation to files read only at its end.

## M138. Reuse the exact color factors across the finite H reconstruction

The M129 reconstruction previously recomputed the H-independent part of
M107 at every H node. For a fixed shift r, these quantities are the color
prefactor, its K-infinity coefficient, the residues at K=1/(q^p*N), the
positive-leaf values at those roots, and the vertex coefficients and their
K-pole decompositions. Inspection of their displayed product formulas shows
that none contains H. Only phi_minus(H), axis(H), and vertex_axis(H) in
the initial row need a new value when the H node changes.

The implementation now forms these factors once in a caller-owned context,
then inserts them into the SAME initial_target formula at each node.
The context checks q, N and operator order, stores only shifts whose input
coefficient is nonzero, and is released with this reconstruction. There is
no global arithmetic cache. First-label reduction and the moving right
rectangles still run at each H value; their mathematical formulas and the
69-node bound are unchanged. With all thirteen nonzero positive shifts,
this reduces factor preparations from 13*69=897 to13, not a claimed69-fold
speedup of the whole calculation. The independent holdout evaluations still
use the uncached path.

Small exact comparisons against the previous committed implementation
matched all24 complete target rows at orders0,...,3, two rational parameter
pairs and three H values. Eight mismatched-parameter contexts were rejected.
The three complete H reconstructions at orders0,1,2 also matched exactly.
These checks took less than a second each and did not evaluate the raw knot
operator or claim its cancellation. The original guarded Mathematica job
remains running; the revised exact target job is still queued, unstarted.

## M139. Correct the scope: the explicit H, actual Ahat, and Lean source L

On2026-10-05 the user explicitly rejected further generic reductions in
place of computing the requested identity. The previous hand work left b_r
as parameters too long. Applicability to the stored operator is not the
same as proving its actual coefficient cancellation. The former unbounded
Mathematica job was terminated (session41701, exit130); the queued rational
pilot was cancelled before execution (session63863, exit143). Neither
returned an annihilation proof.

The replacement calculation uses precisely these inputs:

* Ahat: the M1 raw operator, SHA256
  519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41.
  Its fourteen factored coefficient formulas have the exact-expansion
  receipts in out/qholo/811_direct_symbolic/factored_coefficients.json.
* Seeds: the thirteen explicit Laurent polynomials J(1),...,J(13) from
  out/ladder/8_11_cjones.json. Their equality to the corresponding Jones
  source values is the user's permitted seed assumption; no color check
  is being substituted for the all-index proof.
* L(n): ChannelNetwork811.channelSource, identified with the braid-defined
  Jones sequence by ChannelNetwork811.jones_channel_source. Its exact CAS
  transcription is sourceExpression[v,n], with q=v^-2 and L(n)=J(n+1).

Write j_i(q) for the supplied polynomial J(i+1). The job defines the
ACTUAL recursively generated function, with no free coefficient parameters:

    H(i)=j_i(v^-2), 0<=i<13,
    H(n)=-sum_(r=0..12) a_r(v^-2,v^(-2(n-13)))*H(n-13+r)
                            /a_13(v^-2,v^(-2(n-13))), n>=13.

The induction-step expression being computed is

    E_s=sum_(r=0..13) a_r(v^-2,v^-2s)*L(s+r).

It is used for the precise comparison as follows. If H(i)=L(i) for i<n,
subtract the displayed definition of H(n) from L(n). Multiplication by
the nonzero a_13(v^-2,v^(-2(n-13))) gives E_(n-13), with the ACTUAL
coefficients. Thus proving E_s=0 from the explicit source establishes
L(n)=H(n) by strong induction and the thirteen supplied initial equalities.
This is not a supplied recurrence for a residual, and E_s=0 is not assumed.

The entry point is aj/bench/certificate_811_explicit_mathematica.py. It
compiles the existing M124 arithmetic into a shared Wolfram expression
program. It performs no numerical parameter specialization. Mathematica
loads the fourteen actual coefficient polynomials BEFORE executing that
program. In the revised representation it retains each as heldActual[i]
together with the complete actualCoefficientRules binding it to the
loaded polynomial. It substitutes these exact values before saving any
reported actual coefficient. A row still containing these held names is
only an intermediate expression, not a completed coefficient check.
The emitted program also contains the explicit H definition and the
original source L definition above.

The first output is the ACTUAL pair (T_s(H),B_s) in

    E_s=sum_(h=0..s-1) T_s(q^h)*Psi(s,h)
                         +(T_s(q^s)+B_s)*Psi(s,s).

Here B_s is only the moving-domain row; T_s(q^s) must still be added at
the top. All forty-two interior and forty-two boundary coefficients are
to be combined exactly by Mathematica and saved individually. The reduced
rows with their complete coefficient bindings are saved first. Their
being computed does not mean they vanish:
the remaining finite-difference certificate must cancel the actual sum
and its endpoint. No generic rank experiment or rational-parameter pilot
is part of this run.

The generated input has651826 shared arithmetic nodes. The default
repository memory guard covers BOTH generation and the Wolfram process.
out/qholo/811_explicit_comparison/inputs.json pins its operator, seeds,
source theorem file, compiler and arithmetic-producer hashes. Outputs and
checkpoints are in that same directory. The execution log is
out/qholo/811_direct_symbolic/explicit_mathematica.log. Ann and L=H remain
unproved until the subsequent exact cancellation has actually passed.

The first compiled evaluation inserted the large polynomial expressions
at every intermediate use and did not cancel the small rational factors
until the output. It reached node60000 but returned no target coefficient.
The expression-graph inspection showed severe unreduced-tree growth;
this representation was stopped deliberately (session97348, exit130),
before any memory-guard failure. Its exact input and log are preserved in
811_explicit_comparison_uncombined_attempt and
explicit_mathematica_uncombined_attempt.log. This was not a successful
proof computation and supplies no cancellation result.

The revised evaluator cancels small rational arithmetic as it goes,
collects linear terms in the bound coefficient names, removes unused
expression nodes, and releases intermediates after their last use. The
actual stored coefficient polynomials are then substituted in each output
and the resulting expression combined. These are representation changes
to the SAME explicit identity, not a return to a generic or sampled target.

## M140. Bound the explicit computation's memory and retain the actual factors

The full three-variable calculation stopped with watchdog exit86 at
6,464,624,400 bytes of family physical footprint, with zero added swap.
It returned no completed target coefficient. Its input and log are
preserved as 811_explicit_comparison_three_variable_memory_stop and
explicit_mathematica_three_variable_memory_stop.log. The cap was not raised.

The next batch fixed ONLY the inner label variable H=-1. q and N=q^s
remained symbolic. This is the first of the69 EXACT reconstruction points
justified by M129; it is neither a sample of n nor a sample of q. That
all-shift batch also stopped at the memory limit,6,461,757,056 bytes, with
zero added swap and no coefficient result. It is preserved under
811_explicit_comparison/label_01_all_shifts_memory_stop and its matching
explicit_mathematica_label01_all_shifts_memory_stop.log.

The computation is now split by the actual E-shift contribution as well.
Linearity of the explicitly displayed reductions means that the fourteen
fixed contributions can be saved separately and then added. This does not
replace the supplied operator by a free coefficient family. Every batch
records its actual shift and exact inner-label point, and the sum of all
fourteen is required before using a reconstructed row in the proof.

There is also a coefficient-specific representation improvement. Holding
the ENTIRE a_r as an atomic name hid its known binomial factors from the
denominators they can cancel. The actual stored factorization of a_13
contains, for example, q^3*N^2-1 (and q^5*N^2-1, q^7*N^2-1). The new
program keeps the displayed small factors visible and holds only the
large polynomial core. It checks that knownFactor[r]*actualCore[r] is
exactly the loaded a_r, for all fourteen coefficients, before evaluation.
For example, the displayed factor in a_13 cancels a denominator
1-q^3*N^2 by an explicit sign change, without expanding its large core.
The core's exact stored value is substituted before any actual coefficient
output is saved. The source and thirteen seed inputs are unchanged.

The current concrete batch is
certificate_811_explicit_mathematica.py --label-node 1 --shift 13,
under the default watchdog. It has30827 arithmetic nodes before dependency
pruning. Its outputs belong to
out/qholo/811_explicit_comparison/label_01/shift_13 and its log is
out/qholo/811_direct_symbolic/explicit_mathematica_label01_shift13.log.
At this checkpoint it has passed the exact coefficient-decomposition
check and is still computing. No completed coefficient, cancellation,
or all-index equality is claimed.

## CAS record and checks to preserve

Audit at2026-10-05 10:21UTC: the expected older characteristic-zero
target receipts were checked by exact filesystem paths, including ignored
files, not just a source search. All ten actual_raw9_raw_target_char0_offset
receipts, the three source-solved offsets7/8/9, and the final closure and
readback receipts are absent. The saved actual_raw9_char0_exact_closure_chain
log terminates with "exact readout chain is incomplete; do not restart it".
The final_gate object in char0_raw_sharded_loader_root/exact_closure_sequence
is a required gate in a stage manifest, NOT a successful check result.
The actual_integrated_third_raw_target_circuits_char0 report retains
coefficient bounds and explicitly marks full_coupled_target_flux_found
and ann_all_proved false. These artifacts therefore supply no hidden
completed target identity for the present proof.

The current unbounded Mathematica process was revalidated as actively
computing (kernel PID85027, approximately651 CPU minutes at10:16UTC),
with about804 MB physical footprint and no added swap. Its last output
marker precedes BOTH Activate[...,Sum] and FullSimplify, so that log
does not establish which of those operations is taking the time. The
new exact target projection remains queued on the shared lane, with no
arithmetic output yet. No result from either job is being counted as proof.

At10:36UTC a one-second read-only process sample was saved to
out/qholo/811_direct_symbolic/mathematica_sample_20261005_1036.txt.
The active main-thread frames are inside libWolframEngine, but their
function names are unavailable. The sample therefore does not identify
a particular summation/simplification operation or a completion estimate.
No process was stopped or restarted for this observation.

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
M41–M46 derive the edge difference equation, exact orthogonality, and the
actual one- and two-edge twisted moment relations for the remaining cancellation.
M47 proves arbitrary one-edge moment reduction with nonzero leading coefficients;
M48 records exact transcription audits, including their corrected parity handling.
M49–M51 derive the actual endpoint color charts and the closed negative
single-crossing transform from those finite-source identities.
M53–M55 prove the entire negative-middle contraction. M56–M59 give the
two-edge source and its eight-state comparison. M60–M64 evaluate the leaves,
linearize the positive middle channel and identify the two-base-sum formula.
M65–M73 put the source on a simplex with one moving outer region, prove its
eight-coordinate transports and their rational compatibility, and retain
actual upper values. M74–M76 prove24 concrete canonical primitive families
and the12 nonzero upper formulas with all corner cancellations performed.
M77–M78 give the exact fourteen-color target row and simplify its genuine
denominator inventory. The missing step is to find profiles matching that
row and prove their upper contributions cancel the moving-color layers.
The operator-specific cancellation remains open. No new kernel build has
been claimed.
M80–M81 review the proof dependencies and shorten the negative first-column
argument. M82–M86 give an explicit q-rational target, exact removal of its
middle poles, and a closed finite middle contraction. They replace the
previously unspecified profiles for THESE four coordinates by explicit
formulas. This does not close the other four coordinates or the final
upper-versus-moving-color cancellation.
M87–M88 derive the quadratic finite primitive and both explicit label
transports for the coupled channel in M86; their nonzero leading divisor
is independent of all labels. These supply the remaining source laws,
not a proof of their required operator-specific linear combination.
