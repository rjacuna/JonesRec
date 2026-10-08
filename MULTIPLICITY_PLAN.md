# Multiplicity and AJ: a conditional algebraic program

Repaired 2026-10-08 on branch `newplan`. The previous document's
“Multiplicity AJ Theorem” and completed-proof claim are withdrawn. Neither
minimality of a recurrence nor factorization of a Riley polynomial implies
that theorem. See `PLAN.md` for the corrected census and checked algebra.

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

## 4. Corrected implementation order

1. Use `Character/RileyFamily.lean` and `RileySymmetry.lean` for the eigenvalue
   family and its full relator. Use `RepresentationIdeal.lean` when a full
   matrix-coordinate presentation is needed. Character quotients and
   peripheral eigenvalue maps remain additional constructions.
2. Check exact factorizations and separability. The 43 two-bridge parabolic
   polynomials in the census are squarefree. In particular, `7_4` has degrees
   3+4, and `8_11` has degrees 3+10 with no trefoil linear factor; the previous
   quartic and `(y-1)*psi_4` examples were wrong.
3. The finite-algebra multiplicity and resultant formulas above are now
   kernel-checked, with e_j and f_j both present. Their short exact sequence,
   scalar extension and generation criteria are also proved. Applying them
   to a knot still requires the specified algebra and peripheral function.
4. For a chosen knot, construct the peripheral map and determine its generic
   degrees. Separately prove a regular specialized model and a compatible
   cyclic-module identification, if one is available.
5. Prove that the specified operator annihilates the independently defined
   Jones sequence, then discharge the actual minimality obligations in
   `Ore/Minimal.lean`. Neither this document nor the Riley census closes
   those obligations for the stored `8_11` operator.

Acceptance requires actual data and kernel-checked theorems, with all
remaining hypotheses visible. No axiom named “multiplicity matching” and no
conditional statement with the desired identity as an assumption counts as
an implementation of the missing knot-theoretic bridge.
