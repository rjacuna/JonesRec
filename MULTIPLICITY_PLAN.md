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
polynomial without an additional cyclicity theorem.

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
of the resulting degrees for nonnegative d. It is not automatically d. Other source components may have the same
boundary image and contribute additional summands to its total exponent.
The field-extension degrees in §2 are therefore essential, even after the
ORS group map and its peripheral behavior are completely proved.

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
**four**, not two, complex components.

The reduced nonabelian boundary equation is `L+M^-18`. Including the abelian
component appends `L-1` once to the reduced boundary equation; including its
rank-one block in the norm appends `L-1` once to the characteristic polynomial.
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
| Full two-generator trace coordinates | Proved word normal form, polynomial formulas and character classification; retain the chosen base field. |
| Epimorphisms and character pullback | Proved algebra surjection, kernel quotient and point injection for every group epimorphism. |
| ORS examples and peripheral words | Three continued-fraction witnesses and three full longitude certificates; infinite odd torus family proved. |
| General ORS construction | Still external: formalize the rational-tangle/Farey action or a general free-group normal-closure identity, then prove the peripheral exponent. A numerical orbit test alone is insufficient. |
| Odd torus full character sets | Proved for every T(2,2n+1): point-set equality, realization, irreducible witnesses and n distinct roots; affine component/density packaging remains to formalize. |
| Knot-specific peripheral norm | Proved for every T(2,2n+1), n>0, using the actual word in its rank-n quotient algebra; reducedness, product decomposition and failure of longitude generation are proved. |
| Other two-bridge character curves | Derive the full eigenvalue-family equation, descend to trace coordinates, prove coverage, then test absolute factorization and map degrees. Do not reuse parabolic factor counts as component counts. |
| Other ORS boundary contributions | Construct the image character locus and compute K(lambda^d), component coincidences and ramification separately. |
| Quantum specialization | General regular-localization and companion criteria proved; construct the actual Jones/skein module and compatible regular basis. |
| AJ or minimum-order recurrence | Still open here: prove annihilation of the independently defined sequence, minimum order, and the required module comparison. |

For general two-bridge trace normalization and its defining equation, see
[Macasieb–Petersen–van Luijk, §2.2, Propositions 2.1–2.2](https://www.math.fsu.edu/~aluffi/archive/paper372.pdf).
Their second coordinate is `tr(AB^-1)`; with the convention here it is
`x^2-z=u+2`. This coordinate change must be made before comparing formulas.
The T(2,9) proof above derives its equation and coverage directly.

Acceptance requires actual data and kernel-checked theorems, with remaining
geometric identifications explicitly stated. No axiom named “multiplicity
matching,” or conditional theorem assuming the desired identification,
implements the missing Jones-theoretic bridge.
