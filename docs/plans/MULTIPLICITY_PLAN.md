# Multiplicity and AJ: a conditional algebraic program

Repaired 2026-10-08 on branch `newplan`. The previous document's
“Multiplicity AJ Theorem” and completed-proof claim are withdrawn. Neither
minimality of a recurrence nor factorization of a Riley polynomial implies
that theorem. See `PLAN.md` for the corrected census and checked algebra.

The broader character-variety and ORS argument is now developed in §§4–6.
The concrete test case is `T(2,9)`: its **actual longitude** has characteristic
polynomial `(L+M^-18)^4` and minimal polynomial `L+M^-18` on the full degree-four
nonabelian trace algebra. This is a proved special case of the finite-algebra
formula, and a counterexample to identifying that norm with a minimal
polynomial without an additional cyclicity theorem. The formal development
extends this calculation to every T(2,2n+1), and constructs full Schubert
trace-coordinate quotients for the broader character-variety argument.

## 1. Distinguish the objects and the conjectures

A recurrence polynomial belongs to an Ore algebra. A peripheral ideal comes
from the boundary action on a skein module. A character algebra comes from
representations modulo conjugation. A reduced A-polynomial describes the
one-dimensional boundary image with multiplicities removed. These are
related objects, but their identification requires mathematical theorems.

Fix whether the chosen A-polynomial includes the abelian factor `L-1`.
State an AJ assertion in the corresponding convention, and distinguish an
identity up to a nonzero factor in `C(M)` from equality of reduced zero sets.
Equality of radical ideals in `C[M±1,L±1]` is not automatically the same as
“up to M-only factors”: such factors need not be units in that ring. Localize
in M or explicitly discard vertical components before making that comparison.
Lê states strong and weak versions separately in
[§0.2.1](https://arxiv.org/abs/math/0407521). No general multiplicity refinement
is proved in this repository by the argument below.

A parabolic Riley polynomial is the `s=1` fiber of an eigenvalue family.
Its rational irreducible factors need not label complex character components.
Repeated factors, several distinct factors, a nonreduced representation
scheme, and a nonreduced character scheme are also different assertions.

## 2. The valid commutative-algebra statement

Let K be a field of characteristic zero, and let

    phi(y) = product_j p_j(y)^e_j

be monic, with distinct monic irreducible p_j and positive integers e_j.
Let B = K[y]/(phi), and let multiplication by psi(y) define the K-linear
endomorphism mu_psi of B. Set

    E_j = K[y]/(p_j),
    psi_j = psi mod p_j,
    m_j(T) = minimal polynomial of psi_j over K,
    f_j = [E_j : K(psi_j)].

Then the characteristic polynomial is

    charpoly(mu_psi)(T)
      = product_j Res_y(p_j(y), T - psi(y))^e_j
      = product_j m_j(T)^(e_j * f_j).

The Chinese remainder theorem separates the p_j-primary summands. The
filtration by powers of p_j has e_j successive quotients isomorphic to E_j,
compatible with multiplication by psi. Characteristic polynomials multiply
along an invariant filtration. On E_j, the characteristic polynomial of
multiplication by psi_j is m_j^f_j, which is the displayed norm/resultant.

The complete displayed identity is now proved in
`lean/JonesRec/Character/QuotientMultiplicity.lean` and
`QuotientResultant.lean`, over **any field**, without a characteristic-zero
assumption. `CharacteristicFiltration.lean` proves multiplicativity in a
short exact sequence with compatible endomorphisms. The concrete sequence
`0 → K[y]/f → K[y]/(f*g) → K[y]/g → 0` multiplies by g on the left and reduces
modulo g on the right. It works without coprimality and proves the repeated
factor formula by induction. `FieldMultiplicity.lean` supplies the exponent
`[E:K(x)]` using a tower basis. The resultant identity follows by scalar
extension to an algebraic closure and factorization into linear factors.
The formal resultant is the actual Sylvester determinant with y-degree
bounds `deg f` and `deg psi`, not a renamed characteristic polynomial.

Thus a resultant need not be irreducible, even when p_j is irreducible.
The exponent is e_j*f_j, not automatically e_j. Different j may also give
the same m_j, in which case their exponents add. The reduced image polynomial
retains each distinct m_j once. It is not this characteristic polynomial.

For example, take K=Q, phi=y^2-2 and psi=y^2. The source is a reduced field
of degree two, but multiplication by psi is 2I. Its characteristic polynomial
is `(T-2)^2`, its minimal polynomial is `T-2`, and its image is a single
reduced point. The extra characteristic multiplicity comes from the degree
of the map, with e=1. This also works over Q(M) with phi=y^2-M and psi=y^2.
`lean/JonesRec/Character/MultiplicityCounterexample.lean` checks the rational
matrix example, source separability and the two different degrees.

## 3. Why this does not prove an AJ multiplicity formula

### The quantum action is semilinear

For K_q=C(q,M), the shift satisfies `L*a = sigma(a)*L`, with
`sigma(M)=q*M`. It is sigma-semilinear, not K_q-linear. A companion matrix
records its coordinates, but its ordinary commutative characteristic
polynomial is not a basis-independent characteristic polynomial of that
semilinear action. At q=1, a suitably regular model can become linear.

For a scalar recurrence `a_d L^d + ... + a_0`, the usual companion identity
uses the **leading** coefficient a_d. Its specialization requires a model
whose entries are regular at q=1, with the necessary denominators and a_d
remaining nonzero. There is no evaluation homomorphism from all of C(q,M)
at q=1: the element `(q-1)^(-1)` already prevents one.

`Character/SpecializationExamples.lean` proves that no K-algebra homomorphism
exists from all of K(q) to K. It also checks the polynomial matrix family
`[[a,t],[0,a]]`: its characteristic polynomial stays `(T-a)^2`, whereas
its minimal polynomial changes from `(T-a)^2` for nonzero t to `T-a` at zero.
Thus regular entries alone do not preserve the minimal-polynomial degree.

`Character/RegularSpecialization.lean` supplies a positive criterion. It
constructs evaluation on `K[q]` localized at polynomials nonzero at the
chosen point, proves that characteristic polynomials commute with this
evaluation, and proves that a monic companion matrix over this regular
model specializes to a matrix whose characteristic and minimal polynomials
both equal the specialized defining polynomial. This also covers repeated
factors. Establishing this model and its companion basis for the actual
Jones module remains a separate obligation.

### The needed module identification is an additional theorem

A specialized skein module is not automatically the cyclic module generated
by the colored Jones sequence. Nor does an isomorphism of their reduced
supports identify their lengths or nilpotent structure. One must construct
the map, prove the relevant kernel and image statements, and show that
specialization preserves the needed rank and cyclicity.

For a general compact orientable 3-manifold, the classical skein-to-character
comparison gives the reduced character ring after quotienting by the
nilradical; it cannot be used to recover precisely the nilpotent information
that it removes. See [Bullock](https://arxiv.org/abs/q-alg/9604014). Stronger
reducedness statements require hypotheses. The two-bridge result in Lê,
Corollary 5.8, is one such specific result, not an unconditional FGL theorem
identifying all of the modules in the old argument.

A meridian or longitude **trace** is a character function. An individual
eigenvalue requires a peripheral eigenvalue cover or another specified
extension of coordinates. Identify the longitude multiplication operator
in those coordinates before taking its norm. Do not insert a separate
`L-1` block unless the module and convention actually contain it.

### Minimal and characteristic polynomials need not agree

They agree for a cyclic linear operator, but cyclicity can fail after
specialization. A generic cyclic family can specialize to a scalar matrix.
The minimum-order recurrence of the actual Jones sequence therefore cannot
be identified with the characteristic polynomial of a proposed specialized
module without proving these missing steps.

`Character/CyclicMultiplicity.lean` proves a sufficient condition in the
actual finite algebra: if x generates that algebra over K, multiplication
by x has equal characteristic and minimal polynomials. For a polynomial
quotient, a polynomial g satisfying `g(psi)=y` in the quotient discharges
this condition. This retains the nilpotents; recovering y only in the
reduced quotient would not suffice.

## 4. The character-variety and ORS argument

Work with reduced complex character varieties, and retain peripheral
orientations. For a group epimorphism `f:G_source → G_target`, precomposition
sends representations of the target to representations of the source.
Every target trace function `tr(h)` is the restriction of `tr(g)` for any
preimage `g` of `h`. Consequently the induced map of trace algebras is
surjective. Its spectrum is a closed immersion. The image of a representation
does not change under this pullback, so irreducibility is preserved.

`CharacterPullback.lean` constructs this algebra map, proves surjectivity,
identifies its kernel quotient with the target trace algebra, and proves
injectivity on characters and equality of representation images. Its algebra
is the subalgebra of functions on all field-valued representations generated
by traces. Over C this is the reduced trace algebra; it is not an assertion
about invariant rings of nonreduced representation schemes.

For a two-generator group, the three functions `tr(A),tr(B),tr(AB)` generate
all word traces. `TwoGeneratorCharacters.lean` proves this constructively:
every word matrix is a linear combination of `I,A,B,AB`, with polynomial
coefficients in those three traces. It proves the polynomial evaluation
identity and character classification for any surjective map from the free
group on two generators. When the two meridians are conjugate, only
`x=tr(A)=tr(B)` and `z=tr(AB)` are needed. Neither this reduction nor the
closed immersion comes from counting factors in a parabolic fiber.

### The precise ORS input

Write `r=[a1,...,ak]=1/(a1+1/(...))`. Let `a` denote this integer block and
`a^rev` its reversal. The ORS construction permits

    r_tilde = 2c + [eps1*a, 2c1, eps2*a^rev, 2c2, eps3*a, ...],

with alternating reversal, signs `eps_i=±1`, and integer separators. It gives
an epimorphism preserving the upper meridian pair. In the knot case the
longitude maps to the target longitude to the power `d=sum eps_i`, with the
paper's orientation conventions. These are the existence and peripheral
statements of [ORS, Theorem 1.1, Proposition 5.1, Proposition 6.2 and
Remark 6.3](https://arxiv.org/pdf/0904.1856). The general topological theorem
is an external input, not a Lean axiom or a completed formalization here.

The repaired examples have exact positive-block witnesses:

| Source | Reciprocal continued fraction | Homogeneous (q,p) | d |
|---|---|---|---:|
| `9_1=b(9,1)` | `[3,0,3,0,3]` | `(1,9)` | 3 |
| `9_6=b(27,5)` | `[3,0,3,-2,3]` | `(-5,-27)` | 3 |
| `9_23=b(45,19)` | `[3,-2,3,-2,3]` | `(19,45)` | 3 |

`ORSExamples.lean` checks these continued fractions in integer homogeneous
coordinates, including the common sign in the middle row. The existing
`Quotients/K91`, `K96`, and `K923` files independently construct the group
surjections. The new `Peripheral/` files prove the image of the actual
longitude word in each case, using 1901, 2823, and 4598 verified rewrite
steps. Thus the three examples do not depend on importing the ORS theorem.
Changing the certified longitude exponent from 3 to 1 is rejected by Lean.

There is also a proved infinite family. Put `m=2n+1`, `r=2k+1` and
`N=(mr-1)/2=n+mk`. In the presentations

    G_n=<a,b | a^2=b^(2n+1)>,
    mu_n=b^(-n)*a,
    lambda_n=a^2*mu_n^(-2(2n+1)),

send `a_N → a_n^r` and `b_N → b_n`. The relation is preserved,
`a_n=(b_n^(mk))^-1*a_n^r`, so the map is onto, and direct word calculation
gives `mu_N → mu_n`, `lambda_N → lambda_n^r`.
`TorusEpimorphism.lean` proves all of these identities for every `n,k≥0`,
and the induced character-algebra surjection. The usual identification of
these presentations and peripheral words with oriented torus knot groups
is stated as the topological input, rather than inferred from determinants.

### How peripheral degrees enter the multiplicity plan

A peripheral-preserving epimorphism with longitude exponent d gives the
boundary-eigenvalue map `(M,L) → (M,L^d)` on the pulled-back character locus.
If its generic function field is E over `K=C(M)`, and the target longitude
function is lambda, the relevant exponent is

    [E:K(lambda^d)]
      = [E:K(lambda)] * [K(lambda):K(lambda^d)].

`PeripheralDegree.lean` proves this field-tower identity and the divisibility
of the resulting degrees, including signed integer longitude powers. It is not automatically d. Other source components may have the same
boundary image and contribute additional summands to its total exponent.
The field-extension degrees in §2 are therefore essential, even after the
ORS group map and its peripheral behavior are completely proved.

### Full trace curves beyond the torus example

The general certificate route now works in both trace variables. For the
Schubert word w, write its matrix as

    W=c0*I+c1*A+c2*B+c3*A*B,
    Phi(x,z)=c0+x*c1+(z-1)*c3.

When the universal coefficient identity c1=c2 holds, the matrix identity is

    W*A-B*W=Phi(x,z)*(A-B).

`SchubertTrace.lean` proves this over every commutative ring. It proves that
over an algebraically closed field the full representation trace set is
exactly `Phi(x,z)=0 or z=x^2-2`: it constructs representations at every point,
including the abelian parabola. `SchubertIrreducible.lean` constructs
irreducible witnesses when `z != 2` and `z != x^2-2`. These are actual
representations, not just solutions to necessary trace equations.

`TraceCoordinateAlgebra.lean` proves that the three trace functions generate
the trace algebra and constructs its polynomial-ring quotient. For these
Schubert groups, `SchubertCoordinateAlgebra.lean` identifies the kernel with
vanishing on the displayed trace set. Finally,
`SchubertAffineQuotient.lean` uses Mathlib's Nullstellensatz to prove the
explicit algebra isomorphism

    K[X,Y,Z] / radical(Y-X, Phi(X,Z)*(Z-X^2+2))
       ~= reduced trace algebra of G(p,q).

The radical is part of the statement. This does not assert that the raw
representation scheme or an arbitrary defining equation has no nilpotents.

The certificates in `Character/Curves/` express every word transition,
the symmetry c1=c2, the full trace set, and polynomial factorization identities.
The 9_6 and 8_11 files are kernel-checked. The larger 9_23 file is generated
and reproducible, but its full compilation exceeded the bounded validation
resources in this session; it is excluded from the umbrella import and remains
unverified. Its already checked group and peripheral proofs are unaffected.
The polynomial data are:

| Presentation | Degree in z of Phi | Degrees in z of displayed factors |
|---|---:|---|
| `9_6=b(27,5)` | 13 | 1 + 12 |
| `9_23=b(45,19)` | 22 | 1 + 5 + 16 |
| `8_11=b(27,17)` | 13 | 3 + 10 |

The full integer coefficients are saved in `aj/data/character_curves.json`.
These are identities in x and z, not factorizations of a chosen fiber.
Absolute irreducibility of the displayed factors is not certified here,
so the table does not by itself count complex components. In each case
`Phi(x,2)=1`, eliminating the second reducible trace locus.
`TraceSpecialization.lean` proves the exact compatibility

    Phi(2,2-u)=parabolic Riley polynomial(u).

The first two curves contain the line z=1. The previously certified group
surjections pull back the trefoil representations to that line.
`ORSBoundary.lean` proves on it that the actual source longitude matrix is
`-A^-18`, using the checked cubing of the trefoil longitude. Thus this
locus contributes the boundary equation `L+M^-18`. Determining its total
multiplicity in the full source norm also requires examining the other
factors and their generic boundary-map degrees; the integer 3 in the
longitude map is not that multiplicity.

For 8_11, the cubic factor is

    z^3-2*x^2*z^2+(x^4+2*x^2-3)*z-2*x^4+4*x^2-1.

The full equation does not vanish at (x,z)=(2,1), so the standard trefoil
parabolic character does not occur under the specified meridian assignment.
This is not a proof that every abstract epimorphism to the trefoil group
is impossible.

## 5. A rigorous full-character special case: T(2,9)

Use the Schubert presentation

    G=<A,B | (AB)^4 A = B(AB)^4>,
    x=tr(A)=tr(B),  z=tr(AB),
    F(z)=z^4-z^3-3z^2+2z+1=(z-1)(z^3-3z-1).

Here A and B also denote determinant-one representing matrices when taking
traces. The proof does not specialize x to 2.

**Trace equation.** For any determinant-one pair of equal trace, define
`F_0=1`, `F_1=z-1`, `F_(n+2)=z F_(n+1)-F_n`. The two-by-two
Cayley–Hamilton identity gives

    (AB)^n A - B(AB)^n = F_n(tr(AB))*(A-B).

`TorusTrace.word_difference` proves this over every commutative ring.
Over a field, the relation for n=4 is equivalent to `F(z)=0` or `A=B`.
In the latter case `z=x^2-2`. Conversely, every point with `F(z)=0`
has an actual representation, for every x: choose a nonzero root s of
`s^2-xs+1`, put `u=s^2+s^-2-z`, and take

    A=[[s,1],[0,s^-1]], B=[[s,0],[-u,s^-1]].

The same construction with A=B realizes the abelian parabola. The theorem
`TorusCharacterCurve.full_character_trace_set` proves the resulting exact
point-set description

    X(G) = {(x,z) : (z-x^2+2)*F(z)=0}

in these trace coordinates over an algebraically closed field. Together
with the polynomial trace formulas, this identifies the reduced complex
character variety with that plane curve.

**Nonabelian components.** The normalized pair has a common eigenvector
exactly when `u=0` or `u=(s-s^-1)^2`; this is proved in
`RileyFamilyCharacters.lean`. On F=0 the second possibility would force
`z=2`, but `F(2)=1`. Away from `x^2=z+2` the displayed representation is
therefore irreducible (`curve_witness_irreducible`). Each root of F supplies
an affine line of characters with at most two excluded reducible points.
The explicit Bezout identity

    (-8z^2+2z+7)*F + (2z^3-z^2-5z+1)*F' = 9

shows separability, and Lean proves that F has exactly four distinct complex
roots. Thus the closure of irreducible characters is precisely the four
lines `F(z)=0`. The topological assertion that these are four irreducible
components is the ordinary affine-line/density argument; a separate Lean
scheme-level irreducible-component API has not been supplied.

**The actual longitude.** In the chosen Schubert convention, with
`w=(AB)^4`, the preferred longitude is `reverse(w)*w*A^-16`. The relation
gives the group-word identity

    lambda = A^-1*(AB)^9*A^-17.

For every determinant-one matrix C, another Cayley–Hamilton calculation is

    C^9+I = F(tr(C))*C^4*(C+I).

Hence on F=0, `(AB)^9=-I`, and `lambda=-A^-18`. On the eigenvalue cover
where A has the chosen eigenvalue M, the longitude eigenvalue is therefore
`-M^-18`. `TorusPeripheral.lean` proves the word and matrix identities over
arbitrary commutative rings, not merely on a finite list of points.

**The finite algebra and multiplicity.** The nonabelian coordinate algebra
is `C[x,z]/F(z)`. Pull back along `x=M+M^-1` and pass to `K=C(M)`:

    B=K[z]/F(z), dim_K B=4, lambda=-M^-18 in B.

The universal Riley matrices are defined over this actual quotient algebra.
`TorusMultiplicity.actualLongitude_eq` evaluates their longitude word and
proves that its upper-left entry is the stated scalar. The theorem
`actualLongitude_multiplicity` then proves

    charpoly(mu_lambda) = Res_z(F(z),L+M^-18) = (L+M^-18)^4,
    minpoly(mu_lambda) = L+M^-18.

The result is formalized over any field and any meridian unit; taking
`K=C(M)` is the generic geometric application. This is exactly §2 with all
primary lengths e_j=1. Over C(M) there are four degree-one components with
the same image; over Q(M) the factors have degrees 1 and 3, and their image
field degrees are 1 and 3 because lambda already belongs to the base field.
The factorization into rational degrees 1+3 is therefore compatible with
**four**, not two, complex components. The ORS pullback of the trefoil is the
line z=1. It supplies one of these four summands; the other three lines have
the same longitude image. Thus the ORS map identifies a contribution, but
its longitude exponent 3 does not determine the total norm exponent 4.

The reduced nonabelian boundary equation is `L+M^-18`. Including the abelian
component appends `L-1` once to the reduced boundary equation; including its
rank-one block in the norm appends `L-1` once to the characteristic polynomial.
`AbelianPeripheral.lean` proves directly from every Schubert peripheral
word that its value is 1 when both meridians have the same image.
No statement here identifies either polynomial with the minimum recurrence
of a colored Jones sequence.

### The same formal argument for every T(2,2n+1)

The implementation now extends the special case to every n>0. In
`TorusTraceGeneral.lean`, the recurrence above is proved monic of degree n,
and consecutive terms are coprime. The derivative identity

    (z^2-4) F_n'(z) = (n*z+1) F_n(z) - (2n+1) F_(n-1)(z)

proves separability in characteristic zero. Hence F_n has exactly n distinct
complex roots. The same file proves

    C^(2n+1)+I = F_n(tr(C))*C^n*(C+I)

for every determinant-one two-by-two matrix over a commutative ring.
`TorusWords.lean` identifies the actual Schubert word for `(2n+1,1)` with
`(AB)^n` and its peripheral word with `(BA)^n(AB)^n A^(-4n)`.
`TorusFamilyCharacters.lean` proves the exact full trace set

    {(x,z) : F_n(z)=0 or z=x^2-2},

constructs representations at every point, and proves irreducibility of
the normalized witnesses off `x^2=z+2`. Since F_n(2)=1, the same line/density
argument gives n nonabelian complex character components.

`TorusFamilyPeripheral.lean` proves the actual longitude matrix identity
`lambda=-A^(-4n-2)`. In `TorusFamilyMultiplicity.lean`, this is evaluated in
the universal representation over

    B_n=K[z]/F_n(z),  lambda=-M^(-4n-2),  dim_K(B_n)=n.

That algebra is reduced in characteristic zero. For n>0 the proved results are

    charpoly(mu_lambda)=Res_z(F_n,L+M^(-4n-2))=(L+M^(-4n-2))^n,
    minpoly(mu_lambda)=L+M^(-4n-2).

The same file proves that the longitude generates only the scalar
subalgebra, so it does not generate B_n when n>1. Thus the missing cyclicity
in the old argument fails on an entire family, not only on an abstract
linear-algebra example.

`SplitTraceAlgebra.lean` constructs the evaluation isomorphism from a split,
separable polynomial algebra to the product of its root fields. Applied
over any field containing C, including C(M), it identifies B_n with n
copies of K and proves that the longitude is the same scalar in each copy.
This is the direct-summand interpretation of the repeated norm factor.

## 6. Repair and formalization sequence

| Obligation | Status and next acceptance criterion |
|---|---|
| Full two-generator trace coordinates | Proved word normal form, polynomial formulas, character classification, and an actual polynomial-ring quotient of the trace algebra. Schubert kernels are identified with the explicit radical ideal. |
| Epimorphisms and character pullback | Proved algebra surjection, kernel quotient and point injection for every group epimorphism. |
| ORS examples and peripheral words | Three continued-fraction witnesses and three full longitude certificates; infinite odd torus family proved. |
| General ORS construction | Still external: formalize the rational-tangle/Farey action or a general free-group normal-closure identity, then prove the peripheral exponent. A numerical orbit test alone is insufficient. |
| Odd torus full character sets | Proved for every T(2,2n+1): point-set equality, realization, irreducible witnesses and n distinct roots; affine component/density packaging remains to formalize. |
| Knot-specific peripheral norm | Proved for every T(2,2n+1), n>0, using the actual word in its rank-n quotient algebra; reducedness, product decomposition and failure of longitude generation are proved. |
| Other two-bridge character curves | Full trace equations, coverage and factor identities checked for 9_6 and 8_11; 9_23 certificate generated but full compilation remains unverified. Absolute irreducibility and generic boundary-map degrees remain. |
| Other ORS boundary contributions | Actual boundary equation proved on the trefoil line in 9_6 and 9_23; compute other component images, K(lambda^d), coincidences and ramification separately. |
| Quantum specialization | General regular-localization and companion criteria proved; construct the actual Jones/skein module and compatible regular basis. |
| AJ or minimum-order recurrence | Still open here: prove annihilation of the independently defined sequence, minimum order, and the required module comparison. |

For general two-bridge trace normalization and its defining equation, see
[Macasieb–Petersen–van Luijk, §2.2, Propositions 2.1–2.2](https://www.math.fsu.edu/~aluffi/archive/paper372.pdf).
Their second coordinate is `tr(AB^-1)`; with the convention here it is
`x^2-z=u+2`. This coordinate change must be made before comparing formulas.
The T(2,9) proof above derives its equation and coverage directly.

The next general ORS implementation should first encode the Farey action on
homogeneous rational pairs, with admissible alternating block words and all
sign/orientation data. Its output must include a free-group normal-closure
certificate for the source relator and a separate peripheral-word
certificate. Soundness then constructs the group map, proves surjectivity
from the meridian images, and invokes the already proved trace-algebra
quotient theorem. A rational-number orbit calculation alone does not supply
any of these group or peripheral conclusions.

For the next non-torus multiplicity calculation, extend the existing
four-coefficient word evaluator to the longitude, substitute
`x=M+M^-1, u=M^2+M^-2-z`, and work in the actual quotient
`C(M)[z]/Phi(M+M^-1,z)`. Prove the peripheral matrix preserves the chosen
meridian eigenline there, extract its eigenvalue, then apply the existing
resultant/primary-length theorem. Factor the boundary images and add
exponents when images coincide. This is a concrete acceptance test before
attempting any Jones-module comparison.

Acceptance requires actual data and kernel-checked theorems, with remaining
geometric identifications explicitly stated. No axiom named “multiplicity
matching,” or conditional theorem assuming the desired identification,
implements the missing Jones-theoretic bridge.


## 7. The 8_11 classical skein calculation and localized CRT

Computed 2026-10-09 on `newplan`. Use a chosen spin structure to transport
A=1 to A=-1; Barrett's sign isomorphism must also be applied to peripheral
coordinates. For a two-bridge knot, the specialized universal character
algebra is reduced. These are external topological inputs, rather than
conclusions of the polynomial certificates:
[Barrett, Theorem 1](https://arxiv.org/pdf/gr-qc/9512041),
[Lê, §5.7 and Corollary 5.8](https://arxiv.org/pdf/math/0407521), and
[Lê–Tran, §3.2](https://arxiv.org/pdf/1111.5258).
For arbitrary knots, identifying the specialization with the *reduced*
coordinate ring requires a reducedness theorem; the general statement uses
the universal character algebra before quotienting its nilradical.

In the transported trace coordinates x=tr(a), z=tr(ab), the 8_11 classical
algebra has presentation

    C[x,z]/((z-x^2+2) f3(x,z) f10(x,z)),
    f3(x,z)=(z-2)(x^2-z-1)^2+1.

Here f10 is the explicit monic degree-ten factor in
`aj/data/character_curves.json`, already identified with the full Schubert
trace equation in `Curves/K811.lean`. The abelian factor f0=z-x^2+2 and the
nonabelian factors have degrees 1,3,10 in z. The generic rank is 14, consistent
with the two-bridge skein basis for p=27. The full polynomial is squarefree
over Q(x). Its pairwise resultants are

    Res_z(f0,f3) = x^2-3,
    Res_z(f0,f10) = 9-2x^2,
    Res_z(f3,f10) = 4x^6-36x^4+108x^2-81.

After inverting these polynomials, CRT gives the three summands. In particular,
for F=Q(M), x=M+M^-1,

    F[z]/(f0 f3 f10) ≅ F[z]/f0 × F[z]/f3 × F[z]/f10.

This is a generic decomposition. It does not extend to all meridian fibers:
f0 and f3 intersect at x^2=3,z=1, so their ideals in Q[x,z] are not comaximal.
`PolynomialCRT.lean` proves the algebra equivalence and compatibility with
multiplication. `Curves/K811CRT.lean` checks integral Bezout identities,
nonvanishing at the generic eigenvalue, and ranks 1,3,10. It uses the existing
trace factors, without assuming a Jones/skein module comparison.

`aj/skein_specialization.py` independently checks explicit orthogonal CRT
idempotents summing to 1 and evaluates the actual group relator and longitude
word on each summand over Q(M). This audit inverts the Schubert longitude
and reverses the stored operator's L powers for comparison. Its action is respectively
1, -M^-6, and a nonconstant element of the rank-ten algebra. The rank-ten
longitude is cyclic, with a nonzero exact Krylov determinant at M=2; its
characteristic polynomial H10 is squarefree and has neither 1 nor -M^-6 as
a root. Thus

    N_full(L) = (L-1)(L+M^-6)^3 H10(M,L),
    A_red(L)  = (L-1)(L+M^-6) H10(M,L),
    deg_L N_full = 14,   deg_L A_red = 12.

The reduced rank-three algebra has *scalar* longitude. Its norm has exponent
3, and its longitude minimal polynomial has exponent 1. Exponent 3 records
the degree of its map to the boundary, without requiring nilpotents or three
source components. Exact comparison with stored operator 401 yields

    N_full = monic(epsilon(Ahat_stored)) (L+M^-6),
    monic(epsilon(Ahat_stored)) = (L-1)(L+M^-6)^2 H10.

Here epsilon uses the reciprocal-longitude comparison, with exponent
`13-b` for the stored row `b`. In the raw forward-shift convention of the
Lean rows, `Q=M^2, E=L`, the corresponding factor is `(L+M^6)^2`.
`aj/k811_longitude_matrix.py` exports both exact classical 14-by-14
longitude matrices and verifies the raw-forward identity
`charpoly = monic(epsilon_forward(Ahat_stored))*(L+M^6)`.

This verifies the intermediate exponent 2 for the stored candidate. It does
not prove all-index annihilation or minimum order of that candidate. The
reproducible result, including Bezout witnesses and all three longitude
actions, is `aj/data/k811_skein_specialization.json`.

## 8. Proposed AJ multiplicity bounds: precise scope and definitions

The proposed refinement is a conjecture. Define the upper polynomial using
the *degree-weighted boundary pushforward*, rather than simply multiplying
one equation per source component. Suppose that after adjoining a meridian
eigenvalue and localizing in M, the relevant reduced character algebra E is
finite over F=Q(M). Write E as a product of finite separable fields E_j and
let lambda_j be the actual longitude eigenvalue. Define

    p_j(L) = minpoly_F(lambda_j),
    d_j = [E_j : F(lambda_j)],
    B_full(L) = det_F(L-mu_lambda on E) = product_j p_j(L)^d_j,
    A_red(L) = rad(B_full(L)).

When several p_j coincide, add their exponents. This description applies to
the meridian-eigenvalue pullback; rational components can split under that
base change. The hypothesis that E is finite is explicit: arbitrary knot
character varieties can have higher-dimensional components, so a finite
longitude norm on the entire character algebra is not automatic.

The earlier definition product_i B_i, with B_i a generator of the reduced
image ideal of a rational source component, would count each component once.
It omits d_j. For the 8_11 cubic it contributes one copy of M^6 L+1, whereas
the norm contributes three. Consequently these two definitions of B cannot
be identified. Riley factorization can help compute the source algebra in
the two-bridge setting, but a factor's degree is not automatically its
boundary-map degree; that degree must be computed using the longitude.
Parabolic Riley factors alone do not define this B for arbitrary knots.

Normalize the minimal recurrence by clearing denominators and removing its
common coefficient factor before specializing q=1, Q=M^2, E=L. Its nonzero
specialization P is considered up to F-units. After clearing powers of L,
use the representative with nonzero constant term. Define mix(P) to retain
exactly the rational irreducible factors depending on both M and L, with
their multiplicities; factors solely in M are already units over F, and
factors solely in L are deliberately excluded by this projection.

The user's factor-multiplicity proposal, including equality of mixed-factor
support, is precisely

    mix(A_red) | mix(P) | mix(B_full).

Equivalently, for every mixed irreducible boundary equation f with exponent
m_f in B_full, its exponent e_f in P satisfies 1 ≤ e_f ≤ m_f, and P has no
additional mixed factors. The support condition is part of the conjecture;
placing bounds on known factors alone would not exclude extra factors.

Write C0=C/(L-1)^v_(L-1)(C), removing *all* copies of L-1. The separate order
proposal has its lower and upper endpoints in the order

    deg_L(A_red,0)+1 ≤ ord_L(Ahat_min) ≤ deg_L(B_full,0)+1.

For a minimal Jones recurrence it is an additional conjecture under the
stated finiteness and normalization conventions. Section 9 proves the
corresponding general boundary-image order theorem. It does not follow just
from the mixed-factor inequality:
that inequality leaves L-only factors unrestricted. Even the stronger
A_red,0 | P0 | B_full,0 would bound deg_L(P0), not automatically the
unspecialized recurrence order. To deduce the displayed order inequality
from those divisibilities, one also needs v_(L-1)(P)=1 and preservation of
L-degree under specialization. Vanishing endpoint coefficients can lower
the specialized degree. These obligations must be checked rather than
absorbed into the phrase "specialization is lossy."

For the stored 8_11 candidate, degree is preserved, the L-1 factor occurs
once, and the computed data give

    12 ≤ 13 ≤ 14,       1 ≤ 2 ≤ 3

for order and the M^6 L+1 exponent, respectively. This is evidence for the
proposal, conditional on the candidate being the minimal recurrence.

Finally, specialization can lose cyclicity even for a free family whose
rank is constant. Over Q[h], the matrix [[a,h],[0,a]] has minimal polynomial
(L-a)^2 over Q(h) and (L-a) at h=0, while its characteristic polynomial is
(L-a)^2 throughout. Thus the classical skein/character-ring isomorphism
alone does not determine the specialization of a minimal Jones recurrence.
For 8_11, the computed classical skein algebra retains the full rank 14 and
norm exponent 3. Explaining the intermediate recurrence exponent requires
the actual quantum Jones cyclic module, its specialization, and the maps to
the skein module. The localized boundary-map hypotheses in
[Lê–Tran, §3.3–3.7](https://arxiv.org/pdf/1111.5258) address precisely the kind of
comparison that must still be supplied. No such comparison is claimed here.


## 9. Verified boundary-image degree and order theorem (2026-10-09)

The general algebraic theorem is now proved in Lean, with the source ledger
and exact structural hypotheses in
[`lean/BOUNDARY_ORDER_PROOF.md`](../../lean/BOUNDARY_ORDER_PROOF.md). Let R be the
regular DVR, S a finite free ambient module, N the boundary image, and
E=k⊗S the classical algebra. Let g generate the specialized cyclic image
kernel, A=minpoly(λ), and B=charpoly(multiplication by λ). Then

    deg_L A ≤ deg_L g = rank_R N ≤ dim_k E = deg_L B.

The minimum generic Ore kernel order also equals rank_R N. The proof uses
Ore division, tensor right exactness, PID submodule freeness, base change,
and the minimal/characteristic polynomial degree statements. The finite
free Nakayama basis lift is proved by the local determinant criterion.
A regular monic relation retains degree at q=1; if it specializes into the
image kernel and has the established minimum order, its specialization is
g itself. No degree/order conclusion is assumed as an axiom.

`Ore/CyclicOrder.lean`, `Ore/ClassicalSpecialization.lean`,
`Character/LocalCyclicBasis.lean`, and `Character/BoundaryOrder.lean`
contain these results. The proof distinguishes specialization of N from
its map into specialization of S. Right exactness applies to the map onto
N by definition; no injection of k⊗N into k⊗S is assumed.

This establishes the algebraic boundary theorem. The literature-based
skein/character interpretation and canonical boundary action are explicit
external inputs, not yet instantiated in Lean for 8_11. The factorwise
upper divisibility is not part of this verification. Identifying the
boundary kernel with a minimal Jones annihilator requires its own comparison.
As requested, verification that stored operator 401 annihilates every
colored Jones term and is minimal is deferred. Boden–Curtis supplies the
classical degree-weighted B, without a Jones or skein-module argument.


## 10. Verified specialization obstruction and skein application (2026-10-09)

`Character/SpecializationObstruction.lean` now constructs the exact sequence
and quotient equivalence

    ker(εΘ) / image(ε ker Θ) ≃ (coker Θ)[h],

where εV=V/hV and multiplication by h on the ambient module is injective.
The source is an arbitrary coefficient module; no commutative source ring,
finite rank, generic free module, or Jones sequence is needed. The formal
map from ε ker Θ has its actual quotient domain. Commutation is equivalent
to vanishing of the torsion obstruction, or saturation of the boundary
image. Tensor specialization by R/(h) is formally identified with quotient
specialization, naturally in the module map.

`Character/SkeinBoundaryApplication.lean` applies this to boundary action
on the empty link and transports the kernel through the classical
skein/character identification to character restriction. It also constructs
the image and comparison maps for the localized degree/order theorem.
The exact external inputs and their scope are recorded in
[`lean/SKEIN_OBSTRUCTION_PROOF.md`](../../lean/SKEIN_OBSTRUCTION_PROOF.md).

The application is parameterized by the literature module/action and
localization identifications. Finite freeness, reducedness and the regular
polynomial Ore presentation are explicit inputs where needed; they are not
claimed for all knots from an unrestricted Lê–Tran freeness theorem. The
abstract Tor interpretation is supplied by Stacks; the concrete torsion
obstruction is proved directly in Lean without new axioms. Linearity over
an additional longitude polynomial ring, and the resulting cyclic torsion
presentation by g/A, are not yet formalized. Stored Jones annihilation and
minimality remain deferred.


## 11. Actual quantum first-order longitude computation (2026-10-09)

The matrix in `aj/data/k811_longitude_first_jet.json` is an exact quantum
first jet, modulo (q-1)^2, on 1,y,...,y^13. It is computed from the framed
polygons, with the generic semilinear inverse checked algebraically. Its
classical vacuum Krylov rank is 12, and the first-order kernel-to-cokernel
map has rank one at M=2. Thus a thirteenth boundary cyclic direction occurs
generically; a fourteenth direction at higher order is not ruled out.
The missing classical directions lie in the trefoil longitude fiber.

Stored order-13 operator 401 annihilates this boundary vacuum generically
modulo (q-1)^2, after the database shift x_store=q^-1*Q. This is a truncated
operator check, not all-q colored Jones annihilation or minimality. The
untruncated quantum matrix is still uncomputed. The fully expanded first
slide row, its framing check and character specialization are recorded in
`aj/data/k811_quantum_slide.json`.
