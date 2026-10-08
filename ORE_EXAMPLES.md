# Ore operators, products, and minimal annihilators

This document records the whole mathematical discussion in question-and-answer order. The answers are edited for coherence rather than a verbatim transcript. Corrections to earlier claims are made explicit; in particular, an abstract shift-independence criterion is not presented as an effective general algorithm. The concluding request for a recurrence-free literature example remains unresolved.

## Conventions

Unless stated otherwise, work in the one-variable localized Ore algebra

\[
\mathcal A=K[E;\sigma],\qquad K=\Bbbk(q,M),\qquad \sigma(M)=qM,
\]

where

\[
(Ef)(n)=f(n+1),\qquad (Mf)(n)=q^nf(n),\qquad Ea=\sigma(a)E.
\]

The variable \(q\) is indeterminate, and characteristic zero is assumed in the numerical examples. Rational coefficients require a suitable module on which they act, or sequences interpreted away from singular indices. Nonzero operators have additive orders under multiplication. A monic minimal-order annihilator \(L'\) generates the left annihilator ideal:

\[
\operatorname{Ann}(f)=\mathcal A L'.
\]

Indeed, right division by \(L'\) leaves a remainder of smaller order that still annihilates \(f\), so minimality forces that remainder to be zero. These statements concern the localized one-variable algebra, not an arbitrary multivariable or polynomial-coefficient Ore algebra.

## 1. Products of q-holonomic functions and products of annihilator ideals

**Question.** What is known about products of q-holonomic functions? Are elements of the annihilation ideal products?

**Answer.** Pointwise products of q-holonomic functions are q-holonomic. However, operator multiplication is composition, not pointwise multiplication, and in general

\[
\operatorname{Ann}(f)\operatorname{Ann}(g)
\not\subseteq\operatorname{Ann}(fg).
\]

For example,

\[
f(n)=2^n,\quad g(n)=3^n,\quad P=E-2,\quad Q=E-3.
\]

Then \(Pf=Qg=0\), but

\[
PQ(fg)=(E-2)(E-3)6^n=12\,6^n\ne0.
\]

The product instead satisfies \((E-6)(fg)=0\).

The correct construction uses a balanced tensor product over the multiplication coefficient ring, with diagonal shift action

\[
E(u\otimes v)=(Eu)\otimes(Ev).
\]

Pointwise multiplication maps this tensor product to functions. Thus an annihilator of \(f\otimes g\) annihilates \(fg\), although multiplication may introduce further relations. See the q-holonomic survey listed below.

## 2. An explicit annihilator of fg in terms of P and Q

**Question.** Can you write a formula for some \(L\) in terms of \(P,Q\) in the respective annihilators?

**Answer.** Yes, by the symmetric-product construction. Suppose

\[
P=\sum_{i=0}^{d}p_iE^i,\qquad Q=\sum_{j=0}^{e}q_jE^j,
\qquad p_dq_e\ne0.
\]

Let \(A_P\) be the companion matrix with superdiagonal entries \(1\) and last row

\[
(-p_0/p_d,\ldots,-p_{d-1}/p_d),
\]

and define \(A_Q\) similarly. For

\[
F=(f,Ef,\ldots,E^{d-1}f)^T,\qquad
G=(g,Eg,\ldots,E^{e-1}g)^T,
\]

we have \(EF=A_PF\), \(EG=A_QG\). Set

\[
C=A_P\otimes A_Q,\qquad N=de,\qquad v_0=(1,0,\ldots,0),
\]

and recursively define

\[
v_{k+1}=\sigma(v_k)C.
\]

Then

\[
E^k(fg)=v_k(F\otimes G).
\]

Any nonzero relation \(\sum_{k=0}^{N}\ell_kv_k=0\) gives

\[
L=\sum_{k=0}^{N}\ell_kE^k,\qquad L(fg)=0.
\]

For an explicit determinant formula, let \(r\) be the first dependence index of \(v_0,\ldots,v_r\). Select \(r\) columns \(J\) on which \(v_0,\ldots,v_{r-1}\) form an invertible matrix, and let \(B\) have rows \(v_0|_J,\ldots,v_r|_J\). Then

\[
L=\sum_{k=0}^{r}(-1)^{k+r}\det(B_{\widehat k})E^k
\]

is nonzero and annihilates \(fg\). Determinants are taken over the commutative field \(K\), with powers of \(E\) subsequently placed on the right.

For first-order factors,

\[
P=E-a(M),\quad Q=E-b(M)
\quad\Longrightarrow\quad L=E-a(M)b(M).
\]

If only \(P=E-a\) is first order, define

\[
a^{[j]}=\prod_{t=0}^{j-1}\sigma^t(a),\qquad a^{[0]}=1.
\]

For \(a\ne0\),

\[
L=\sum_{j=0}^{e}\frac{q_j}{a^{[j]}}E^j
\]

annihilates \(fg\). Clear denominators to return to polynomial or Laurent-polynomial coefficients; singular-index issues must be handled separately.

## 3. Does L=AB imply multiplicative factorization of solutions?

**Question.** Suppose an operator divides another, i.e. \(L=AB\). Is a solution of \(A\) or \(B\) a factor of a solution of \(L\)?

**Answer.** Not as a product of solutions of the two factors. Composition gives

\[
\ker B\subseteq\ker(AB),\qquad B(\ker(AB))\subseteq\ker A.
\]

There is always an exact sequence

\[
0\longrightarrow\ker B\longrightarrow\ker(AB)
\xrightarrow{B}\ker A\cap\operatorname{im}B\longrightarrow0.
\]

To obtain a solution of \(ABh=0\), solve \(Au=0\), then solve the inhomogeneous equation \(Bh=u\).

Example:

\[
A=E-2,\quad B=E-3,\quad
\ker(AB)=\{c2^n+d3^n\},
\]

whereas products of nonzero solutions of \(A\) and \(B\) are multiples of \(6^n\), which do not solve \(ABh=0\).

If a nowhere-zero solution \(b\) of \(B\) is known, writing \(h=bv\) produces a conjugated equation:

\[
Lh=0\iff(b^{-1}Lb)v=0.
\]

For \(B=E-r\), \(Eb=rb\), one has

\[
b^{-1}Bb=r(E-1),\qquad
b^{-1}Lb=(b^{-1}Ab)r(E-1).
\]

The quotient \(v\) does not generally solve \(Av=0\).

## 4. Applying the right factor to a solution

**Question.** I see: \(L=PQ\) and \(Lf=0\) imply that \(Qf\) is a solution of \(P\).

**Answer.** Exactly:

\[
P(Qf)=PQf=Lf=0.
\]

The resulting solution may be zero. It is nonzero precisely when \(f\notin\ker Q\).

## 5. If Qf=0, may L be replaced by Q?

**Question.** Whence \(L\) is not actually minimal and we may replace \(L\) with \(Q\).

**Answer.** Yes, if \(Qf=0\) and \(P\) has positive order. Then

\[
\operatorname{ord}(Q)<\operatorname{ord}(PQ).
\]

Conversely, if \(PQ\) is minimal for nonzero \(f\) and \(P\) has positive order, necessarily \(Qf\ne0\).

## 6. Does minimality of P for Qf imply minimality of PQ for f?

**Question.** If \(Qf=h\) and \(P\) is the minimal annihilator of \(h\), does this imply \(PQ\) is minimal for \(f\)? Suppose a smaller minimal \(L'\) exists; can divisibility give a smaller cofactor annihilating \(h\)?

**Answer.** Not without an additional divisibility hypothesis. Take

\[
f(n)=2^n,\quad Q=E-3,\quad h=-2^n,\quad P=E-2.
\]

Then \(P\) is minimal for \(h\), but \(PQ\) has order two while the minimal annihilator of \(f\) is \(L'=E-2\).

The correct divisibility is

\[
PQ=RL',
\]

not that \(PQ\) divides \(L'\). Nor does \(PQ=RL'\) imply that \(Q\) right-divides \(L'\).

What follows unconditionally is that \(PQ\) is minimal among annihilators of \(f\) that are right-divisible by \(Q\):

\[
(TQ)f=0\iff T(Qf)=0.
\]

## 7. Why is Qf=-2^m?

**Question.** How is \(Qf=-2^m\)?

**Answer.** With \(f(m)=2^m\), \(Q=E-3\),

\[
(Qf)(m)=f(m+1)-3f(m)
=2^{m+1}-3\cdot2^m=-2^m.
\]

The notation means \(-(2^m)\), not \((-2)^m\).

## 8. The added divisibility hypothesis

**Question.** Suppose you can prove that minimal \(L'\) is right-divisible by \(Q\), and \(P\) is minimal for \(Qf\). Then does \(PQf=0\) imply \(PQ\) is minimal?

**Answer.** Yes. Write \(L'=P'Q\). Then \(P'(Qf)=0\), so

\[
\operatorname{ord}(P')\ge\operatorname{ord}(P).
\]

Hence

\[
\operatorname{ord}(L')\ge\operatorname{ord}(PQ).
\]

Since \(PQ\) annihilates \(f\), minimality of \(L'\) supplies the reverse inequality. Equality follows.

## 9. A right factor of the minimal annihilator divides every annihilator

**Question.** If \(L'\) has an irreducible right factor \(Q\), then \(Q\) right-divides every \(L\in\operatorname{Ann}(f)\).

**Answer.** Yes; irreducibility is unnecessary. If \(L'=BQ\), then

\[
L=RL'=RBQ.
\]

Minimality of \(L'\) is essential to this argument.

## 10. Counterexample when L' is not minimal

**Question.** Example?

**Answer.** Take \(f(n)=2^n\),

\[
\widetilde L=(E-2)(E-3),\qquad Q=E-3.
\]

The operator \(\widetilde L\) annihilates \(f\) and has irreducible right factor \(Q\). But \(E-2\) also annihilates \(f\), and is not right-divisible by \(E-3\). A quotient would have order zero, so comparing leading coefficients in

\[
E-2=a(M)(E-3)
\]

forces \(a=1\), contradicting the constant coefficients.

## 11. What does irreducibility of P imply?

**Question.** Let minimal \(L'\) satisfy \(L=RL'\) for all annihilators. If \(L=PQ\), then \(PQ=RL'\). What follows if \(P\) is irreducible?

**Answer.** Either \(Qf=0\), or \(P\) is minimal for \(Qf\). In the second case, if \(H\) is the minimal annihilator of \(Qf\), then \(P=TH\). Since \(Qf\ne0\), \(H\) is a nonunit, and irreducibility makes \(T\) a unit.

This does not establish minimality of \(PQ\) for \(f\).

A sharper formula, for \(Qf\ne0\), is

\[
\operatorname{ord}(L')=
\operatorname{ord}(P)+\operatorname{ord}\bigl(\operatorname{gcrd}(L',Q)\bigr).
\]

Indeed, minimality of \(P\) for \(Qf\) implies

\[
\mathcal A L'\cap\mathcal A Q=\mathcal A PQ,
\]

so \(PQ\) is a least common left multiple. Apply the order identity for GCRD and LCLM. Consequently,

\[
PQ\text{ is minimal for }f
\iff Q\text{ right-divides }L'.
\]

## 12. Independently knowing the minimal order

**Question.** If I independently compute \(\operatorname{ord}(L')\), can I show \(PQ=L'\)?

**Answer.** If that order equals \(\operatorname{ord}(PQ)\), then

\[
PQ=RL',\qquad \operatorname{ord}(R)=0.
\]

Thus \(PQ=r(M)L'\), with \(r\in K^\times\). Equality holds after monic normalization. Irreducibility of \(P\) is unnecessary. Even a lower bound matching the known order of \(PQ\) suffices.

## 13. Can the order be established from f?

**Question.** Can the order of \(L'\) be established from \(f\)?

**Answer.** The exact characterization is

\[
\operatorname{ord}(L')=
\min\{r:f,Ef,\ldots,E^rf\text{ are dependent over }K\}
=\dim_K\operatorname{span}_K\{E^jf:j\ge0\}.
\]

This is a characterization, not an automatic effective method. A known order-\(N\) annihilator supplies an upper bound; independence of the first \(N\) shifts supplies the matching lower bound.

Finite samples do not generally certify this independence when coefficient degrees are unrestricted. With a proved degree bound \(D\), however, candidate recurrences can be tested through the finite coefficient ansatz

\[
a_j(M)=\sum_{t=0}^{D}c_{j,t}M^t,
\]

whose sample matrix has entries \(q^{tn}f(n+j)\). Full column rank excludes this bounded class, not all unrestricted rational-coefficient recurrences.

## 14. Without computing L'

**Question.** I meant without computing its \(L'\).

**Answer, corrected.** A structural lower-bound proof can avoid calculating the coefficients of \(L'\). But proving shift independence may be the entire difficult part. The criterion by itself is not a shortcut.

## 15. Does a Wronskian suffice?

**Question.** How can you show that—just a Wronskian?

**Answer.** A standard Casoratian tests independence over shift constants, not over \(K\).

Example:

\[
f(n)=q^{n(n-1)/2},\qquad Ef=Mf.
\]

Thus \(f,Ef\) are dependent over \(K\), while

\[
\det\begin{pmatrix}f(n)&f(n+1)\\f(n+1)&f(n+2)\end{pmatrix}
=(q-1)q^{2n}f(n)^2\ne0.
\]

The coefficients themselves change under shift.

An abstract determinant certificate would work if one had explicit \(K\)-linear maps \(\lambda_i:V\to K\):

\[
\det(\lambda_i(E^jf))\ne0
\implies f,Ef,\ldots,E^{N-1}f\text{ are independent over }K.
\]

However, constructing these maps and computing their values was not justified in the original answer. This formal observation is not a general usable algorithm.

## 16. Does checking the order establish minimality?

**Question.** That would establish minimality by just checking the order.

**Answer, corrected.** Logically yes: a proved lower bound matching a known upper bound establishes minimality. But obtaining that lower bound is not in general an easy rank calculation, and cannot be replaced by reading the order of a known annihilator.

## 17. Why do Garoufalidis–Koutschan use powers and factor exclusion?

**Question.** Why did Garoufalidis and Koutschan spend so much effort constructing powers and excluding factors if there is an easy linear-algebra answer?

**Answer.** There is no general easy linear-algebra answer. In their paper on the knot \(7_4\), the relevant constructions are exterior powers, not symmetric powers. A right factor of order \(k\) yields a one-dimensional top exterior-power object, hence a first-order factor in the corresponding exterior-power construction. Algorithms excluding those factors can certify irreducibility and thereby minimality.

A known order-\(N\) annihilator \(L\) gives a formal module \(\mathcal A/\mathcal A L\) of dimension \(N\). The natural surjection

\[
\mathcal A/\mathcal A L\longrightarrow\mathcal A f
\]

need not be injective. Proving injectivity is exactly the missing minimality proof; rank calculations in the formal module do not settle it.

## 18. Acknowledgment of the overstatement

**Question.** So you made it up. You explicitly said you could find the order from shifts without knowing coefficients.

**Answer.** The shift-independence characterization is correct, but presenting it as an accessible general computation was unjustified. No concrete construction of the required \(K\)-linear maps, and no general finite certificate, was supplied. The original answer confused a characterization with an effective method and subsequent answers reinforced that misleading impression.

## 19. Elementary examples of structural order proofs

**Question.** Examples where the structure of \(f\) establishes the minimal order without computing its minimal annihilator?

**Answer.** Two elementary families illustrate the distinction.

### Distinct exponentials

For distinct positive rational \(c_i\) and nonzero rational \(u_i\),

\[
f(n)=\sum_{i=1}^{r}u_i c_i^n
\]

has minimal order \(r\) over \(\mathbb Q(q,M)\).

To establish independence of \(c_i^n\) over this field, clear coefficient denominators and expand the coefficients in powers of \(M\). A relation becomes a constant-coefficient relation among exponentials with distinct bases \(c_iq^t\). A Vandermonde determinant proves their independence. Another Vandermonde matrix, \((c_i^j)\), proves independence of the first \(r\) shifts of \(f\). The operator \(\prod_i(E-c_i)\) gives the upper bound.

In particular, for \(f=2^n+3^n\), a relation \(af+bEf=0\) gives

\[
(a+2b)2^n+(a+3b)3^n=0,
\]

forcing \(a=b=0\). Its minimal order is two.

### Polynomial sequences

For \(f(n)=n^d\), the minimal order is \(d+1\). The upper bound is supplied by \((E-1)^{d+1}\).

After clearing denominators, a lower-order shift relation becomes

\[
\sum_t q^{tn}P_t(n)=0,
\]

where the \(P_t\) are polynomials of degree at most \(d\). To isolate one index \(t_0\), apply

\[
\prod_{t\ne t_0}(E-q^t)^{d+1}.
\]

It kills all other terms and acts invertibly on the finite-dimensional space \(q^{t_0n}\mathbb Q(q)[n]_{\le d}\). Hence every \(P_t\) vanishes. The polynomials \((n+j)^d\), \(0\le j\le d\), are independent, as follows by expanding them and using a Vandermonde matrix. Therefore the first \(d+1\) shifts are independent over \(K\).

These are elementary examples, not the requested nontrivial literature example.

## 20. A literature example: torus-knot colored Jones polynomials

**Question.** Something nontrivial from the literature.

**Answer originally supplied.** Anh T. Tran, *Proof of a stronger version of the AJ conjecture for torus knots*, §1, Propositions 1.3 and 1.7, uses degree arguments to exclude lower-order recurrences. This avoids exterior-power irreducibility computations, but it does use known recurrences. It therefore does not meet the stronger requirement clarified in the next question.

Use Tran's convention \(M=t^{2n}\), \(EM=t^2ME\).

### T(a,b), with coprime a,b>2

The paper constructs an order-three annihilator. It uses an inhomogeneous relation

\[
J(n+2)=t^{-4ab(n+1)}J(n)+g(n+1)
\]

and the lowest-degree formula

\[
\ell_n=-abn^2+ab+
\frac{1-(-1)^{n-1}}2(a-2)(b-2).
\]

A hypothetical order-at-most-two recurrence is reduced, using the known inhomogeneous relation, to

\[
B(t,M)J(n)+A_1(t,M)J(n+1)+C(t,M)=0.
\]

After clearing denominators, nonzero coefficient polynomials evaluated at \(M=t^{2n}\) have eventually affine lowest degrees. The two Jones terms have quadratic lowest-degree growth. Their lowest degrees would have to agree, requiring an eventually affine function to equal

\[
\ell_{n+1}-\ell_n=-ab(2n+1)-(-1)^n(a-2)(b-2),
\]

which is impossible because of the nonzero parity term. Cases with just one Jones term are excluded by quadratic versus affine growth. The minimal order is three.

### T(2,b), with odd b>2

The paper uses

\[
J(n+1)=-t^{-(4n+2)b}J(n)+t^{-2nb}[2n+1]
\]

and \(\deg_t^-J(n)=-2bn^2+2b\). A hypothetical order-one relation reduces to a Jones term with quadratic degree growth plus a term with affine growth, which cannot cancel unless the relation is zero. A known order-two annihilator gives the upper bound. Thus the minimal order is two.

## 21. The stronger requirement: no known recurrence at all

**Question.** That still uses the inhomogeneous recurrence. I meant a way without knowing any recurrence.

**Answer.** Correct. Tran's argument does not meet this requirement. It uses an inhomogeneous recurrence for the lower bound and a homogeneous recurrence for the upper bound.

No verified nontrivial literature example meeting the stronger requirement was supplied in this discussion. This is a limitation of the evidence supplied, not a theorem that such examples do not exist.

To determine exact order \(N\) without using any known recurrence, one must independently prove both

\[
f,Ef,\ldots,E^{N-1}f\text{ are independent over }K
\]

and

\[
f,Ef,\ldots,E^Nf\text{ are dependent over }K.
\]

The latter establishes the existence of a recurrence even if its coefficients are not calculated. Merely stating these conditions does not provide a way to prove them.

## Sources consulted

These sources support the background and the identified literature examples. The elementary computations above are included with proofs. No source below is asserted to solve the final recurrence-free literature request.

- Stavros Garoufalidis and Thang T. Q. Lê, *A survey of q-holonomic functions*, arXiv:1601.07487. https://arxiv.org/abs/1601.07487
- Ore-algebra operator documentation, including symmetric products. https://www3.risc.jku.at/research/combinat/software/ore_algebra/doc/ore_operator.html
- Stavros Garoufalidis and Christoph Koutschan, *Irreducibility of q-difference operators and the knot 7_4*, Algebraic & Geometric Topology 13 (2013), 3261–3286. https://people.mpim-bonn.mpg.de/stavros/publications/printed/irreducibility_of_qdifference_operators_and_the_knot_7_4.pdf
- Anh T. Tran, *Proof of a stronger version of the AJ conjecture for torus knots*, arXiv:1111.5065, particularly §1. https://arxiv.org/abs/1111.5065
- Ore-polynomial Euclidean algorithms and one-sided gcd/lcm background: *Univariate Ore polynomial rings in computer algebra*. https://scispace.com/pdf/univariate-ore-polynomial-rings-in-computer-algebra-1hiy7x76ow.pdf

## Final status

The operator-factorization arguments and elementary examples are established above. The claimed general easy linear-algebra shortcut was withdrawn. The torus-knot literature example proves minimality using degree arguments but depends on known recurrences. The request for a nontrivial literature example determining exact minimal order without any known recurrence remains unanswered.
