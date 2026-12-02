# Verification and formalization plan: repaired mathematical statements

> **Superseded for the U/V formalization workstream (2026-10-20):** see
> [FORMALIZATION_PLAN.md](FORMALIZATION_PLAN.md), the active plan to formalize
> the exact Sage skein/fusion/slide algorithm. The older character-variety and
> minimality material below is retained as historical and independent context.


Revised 2026-10-09 on branch `newplan`. This replaces the incorrect polynomial,
component-count and minimality assertions in the previous version. Exact
computations are recorded in `aj/data/riley_census.json`; their scope is
**parabolic Riley polynomials over Q**, not complex character components.


The broader character-variety and ORS repair is developed in
`MULTIPLICITY_PLAN.md`, §§4–6. It includes full two-generator trace coordinates,
character-algebra pullback, exact ORS continued-fraction witnesses and
longitude maps for `9_1`, `9_6`, `9_23`, an infinite torus epimorphism family,
and a full-character `T(2,9)` multiplicity theorem for its actual longitude.
The latter has characteristic polynomial `(L+M^-18)^4` and minimal polynomial
`L+M^-18`; it does not establish an AJ identity.

## 1. Definitions and logical boundaries

### Plats and branched covers

Use the standard terminology: a **2m-plat** closes a braid in `B_(2m)` with
m top caps and m bottom cups. Its bridge sphere lifts to a Heegaard splitting
of the double branched cover of genus m-1. This gives an upper bound on the
minimal Heegaard genus; it does not prove that the minimal genus is m-1.
For a nontrivial two-bridge knot `b(p,q)`, the double branched cover is a lens
space (with orientation-dependent parameter conventions), and its first
homology is cyclic of order p = det(K). For a knot admitting a three-bridge
presentation, H1 of the cover has at most two nontrivial invariant factors:
`Z/d1 ⊕ Z/d2`, where d1 divides d2 and d1*d2 = det(K); allow d1=1.

Divisibility of determinants is an obstruction to a meridian-preserving
knot-group epimorphism, not a construction of one. Such an epimorphism descends
to the orbifold groups obtained by killing meridian squares, then to the
index-two branched-cover groups and their abelianizations. A lens-space cover
by itself supplies no compatible map of knot complements. A composite
number p is therefore not a sufficient epimorphism criterion.

### Riley's normalization

Fix odd coprime p,q with p>1 and 0<q<p. Use

    G(p,q) = <x,y | w x = y w>,
    w = x^e1 y^e2 ... x^e(p-2) y^e(p-1),  e_i = (-1)^floor(i*q/p),
    X = [[1,1],[0,1]],  Y = [[1,0],[-u,1]],  W = w(X,Y),
    phi_(p,q)(u) = W[0,0].

The polynomial has degree (p-1)/2, constant coefficient 1, and leading
coefficient ±1. The word has `W[1,0] = -u*W[0,1]`, and its complete relator is

    W X - Y W = [[0, phi], [u*phi, 0]].

Thus its roots give the normalized parabolic representations. The word and
polynomial depend on the chosen Schubert representative. We retain KnotInfo's
input fraction and, when q is even, explicitly use the odd representative
p-q. This may select the mirror representative; its abstract knot group is
isomorphic, and the recorded polynomial belongs to that chosen presentation.
Oriented peripheral data require a separate convention. Do not compare
polynomials from different conventions without a change of coordinates. See [Kitano–Morifuji, §§1–2](https://arxiv.org/abs/1609.07819)
and [Riley's original paper](https://doi.org/10.1112/plms/s3-24.2.217).

### Parabolic slices, character curves and fields of definition

Keep three different objects separate:

* The representation variety `Hom(G, SL2)`.
* Its character variety, the affine quotient by conjugation; for a nonabelian
  component discussion use the closure of characters of irreducible
  representations. Reducible nonabelian representations can have the same
  characters as abelian ones.
* The parabolic slice, obtained by imposing meridian trace 2. For two-bridge
  knots the above normalization reduces it to finitely many roots of phi.

A Q-irreducible factor of phi describes a Galois orbit of parabolic roots.
It does **not** in general describe one irreducible complex character curve.
Rational irreducibility is not absolute irreducibility. An irreducible curve
can also have a reducible special fiber. An irreducible specialization can
prove rational irreducibility of a monic family when factor degrees are
preserved, but still does not prove geometric irreducibility.

There is a direct knot counterexample to the old rule: `7_1 = T(2,7)` has
prime determinant 7 and Q-irreducible parabolic phi of degree 3, but has three
irreducible nonabelian complex character curves. For coprime integers a,b>1, `T(a,b)` has
`(a-1)(b-1)/2` such curves and one additional abelian curve. Thus
`8_19 = T(3,4)` has **three**, not one, nonabelian curves.
See [Muñoz, Proposition 2.3 and Theorem 3.1](https://arxiv.org/abs/0901.1783).

## 2. Recomputed two-bridge census

The following is exhaustive for two-bridge knots with 7, 8 or 9 crossings.
The determinant is the first coordinate p. The last column lists degrees of
**Q-irreducible parabolic factors**, with multiplicity, and never counts
complex curves. Every listed polynomial is squarefree. Input fractions and
bridge indices come from [KnotInfo](https://knotinfo.math.indiana.edu/);
polynomials, factorization products, degrees, squarefreeness and full matrix
relators are recomputed by `aj/riley.py`, not copied from the old plan.

### 7 crossings

| Knot | KnotInfo (p,q) | Odd q used | deg(phi) | Rational factor degrees |
|---|---|---:|---:|---|
| 7_1 | (7, 1) | 1 | 3 | 3 |
| 7_2 | (11, 5) | 5 | 5 | 5 |
| 7_3 | (13, 3) | 3 | 6 | 6 |
| 7_4 | (15, 11) | 11 | 7 | 3 + 4 |
| 7_5 | (17, 5) | 5 | 8 | 8 |
| 7_6 | (19, 7) | 7 | 9 | 9 |
| 7_7 | (21, 8) | 13 | 10 | 4 + 6 |

### 8 crossings

| Knot | KnotInfo (p,q) | Odd q used | deg(phi) | Rational factor degrees |
|---|---|---:|---:|---|
| 8_1 | (13, 6) | 7 | 6 | 6 |
| 8_2 | (17, 3) | 3 | 8 | 8 |
| 8_3 | (17, 4) | 13 | 8 | 8 |
| 8_4 | (19, 14) | 5 | 9 | 9 |
| 8_6 | (23, 7) | 7 | 11 | 11 |
| 8_7 | (23, 9) | 9 | 11 | 11 |
| 8_8 | (25, 9) | 9 | 12 | 12 |
| 8_9 | (25, 7) | 7 | 12 | 12 |
| 8_11 | (27, 10) | 17 | 13 | 3 + 10 |
| 8_12 | (29, 12) | 17 | 14 | 14 |
| 8_13 | (29, 8) | 21 | 14 | 14 |
| 8_14 | (31, 12) | 19 | 15 | 15 |

### 9 crossings

| Knot | KnotInfo (p,q) | Odd q used | deg(phi) | Rational factor degrees |
|---|---|---:|---:|---|
| 9_1 | (9, 1) | 1 | 4 | 1 + 3 |
| 9_2 | (15, 7) | 7 | 7 | 7 |
| 9_3 | (19, 3) | 3 | 9 | 9 |
| 9_4 | (21, 5) | 5 | 10 | 10 |
| 9_5 | (23, 17) | 17 | 11 | 11 |
| 9_6 | (27, 5) | 5 | 13 | 1 + 12 |
| 9_7 | (29, 9) | 9 | 14 | 14 |
| 9_8 | (31, 11) | 11 | 15 | 15 |
| 9_9 | (31, 7) | 7 | 15 | 15 |
| 9_10 | (33, 23) | 23 | 16 | 6 + 10 |
| 9_11 | (33, 14) | 19 | 16 | 16 |
| 9_12 | (35, 13) | 13 | 17 | 17 |
| 9_13 | (37, 11) | 11 | 18 | 18 |
| 9_14 | (37, 8) | 29 | 18 | 18 |
| 9_15 | (39, 16) | 23 | 19 | 19 |
| 9_17 | (39, 14) | 25 | 19 | 7 + 12 |
| 9_18 | (41, 17) | 17 | 20 | 20 |
| 9_19 | (41, 16) | 25 | 20 | 20 |
| 9_20 | (41, 11) | 11 | 20 | 20 |
| 9_21 | (43, 12) | 31 | 21 | 21 |
| 9_23 | (45, 19) | 19 | 22 | 1 + 5 + 16 |
| 9_26 | (47, 18) | 29 | 23 | 23 |
| 9_27 | (49, 19) | 19 | 24 | 24 |
| 9_31 | (55, 21) | 21 | 27 | 7 + 20 |

### Concrete corrections

For `7_4 = b(15,11)` in the displayed convention,

    phi = -(u^3 + 4u^2 + 4u - 1)(u^4 + 3u^3 + 2u^2 + 1).

For `8_11 = b(27,17)`,

    phi = -(u^3 + 2u^2 + u - 1)
           (u^10 + 5u^9 + 13u^8 + 19u^7 + 17u^6 + 7u^5
            - 2u^3 + u^2 + 2u + 1).

In particular phi_(27,17)(1) = -192, so the former `(u-1)` factor is false.
The old assertion of an epimorphism from `8_11` onto the trefoil must not be
used. `NoTrefoil811.lean` rules out the displayed standard meridian assignment;
it does not claim nonexistence for every possible assignment. In contrast, the listed `9_6` and `9_23` polynomials do have the trefoil
factor `u-1`. The sufficient divisibility theorem for these specified Riley
presentations is [Kitano–Morifuji, Theorem 3.1](https://arxiv.org/abs/1609.07819);
invoking that published theorem is separate from proving it in Lean. For `9_1`,
`9_6` and `9_23`, the implementation instead gives explicit surjections of the
Schubert presentations: full relators reduce to the identity in
`<a,b | a^2=b^3>`, and the images generate the target. No polynomial-divisibility
implication is assumed by those proofs.
`9_23` has three rational parabolic factors, of degrees 1,5,16, not two.
The original census also missed reducibility at `9_10`, `9_17`, `9_31` and
omitted the two-bridge torus knot `9_1` entirely.

Even as bare polynomials, the four explicit "irreducible" examples in the
old plan were false:

    u^4 - 3u^3 + 4u^2 - 3u + 1 = (u-1)^2 (u^2-u+1),
    u^4 - 5u^3 + 8u^2 - 5u + 1 = (u-1)^2 (u^2-3u+1),
    u^5 - 5u^4 + 11u^3 - 13u^2 + 7u - 1
      = (u-1)(u^4-4u^3+7u^2-6u+1),
    u^5 - 7u^4 + 17u^3 - 19u^2 + 9u - 1
      = (u-1)(u^4-6u^3+11u^2-8u+1).

Their degrees also disagree with (p-1)/2 for the claimed knots.

## 3. Three-bridge knots at eight crossings

The following invariant factors are computed from the Smith form of `V+V^T`
for a Seifert matrix V obtained from the KnotInfo diagram. The JSON retains V
so that the computation is reproducible. Empty cyclic factors are omitted.
No character-variety decomposition is inferred from this homology.

| Knot | det(K) | Nontrivial invariant factors of H1(double cover) |
|---|---:|---|
| 8_5 | 21 | 21 |
| 8_10 | 27 | 27 |
| 8_15 | 33 | 33 |
| 8_16 | 35 | 35 |
| 8_17 | 37 | 37 |
| 8_18 | 45 | 3, 15 |
| 8_19 | 3 | 3 |
| 8_20 | 9 | 9 |
| 8_21 | 15 | 15 |

Having three meridian generators does not automatically produce an ideal
in two variables. Start with matrix entries for each generator, determinant
one equations, and all relator entries; a smaller coordinate presentation
needs its own conjugation normalization, elimination and coverage proof.
The noncyclic homology of `8_18` is not a proof of splitting into specified
abelian, dihedral or metabelian **curves**. Isolated representations, components
over Q, and components over C must not be interchanged.

The former pretzel identifications and component counts for `8_5`, `8_10`,
`8_15`, `8_16`, `8_17`, `8_18`, `8_20`, `8_21` are withdrawn pending a
presentation-specific computation or precise theorem. Epimorphisms require
actual relator-compatible images; informal "twist cancellation" is not a
proof. The implementation now supplies explicit surjections onto the trefoil
presentation for the saved Wirtinger presentations of `8_5`, `8_10`, `8_19`
and `8_20`. Every relator and surjectivity is checked in Lean. The input PD
codes, signed relators and generator images are in
`aj/data/trefoil_quotients.json`; the identification with the named knot
complements remains the external KnotInfo/Sage input theorem. For `8_18`, [Cho–Kim–Kim–Yoon, §8](https://arxiv.org/abs/2204.00319)
computes the parabolic space and its diagrammatic symmetries. Their statements
about parabolic classes are not a count of the full complex character curves.

## 4. Execution in this repository

### Phase 1: reuse the existing plat formalization

Do not rebuild the already general plat engine. Relevant existing modules:

* `lean/JonesRec/Engine/Plat/Data.lean`: arbitrary pairings and strand counts.
* `lean/JonesRec/TL/KLPlat.lean`: cabled plat bracket and projectors.
* `lean/JonesRec/Recon/Plat/Specialise.lean`: specialization of plat values.
* `lean/JonesRec/Recon/Plat/Merge.lean`: `tr_PoutP_knot` already merges cable
  projectors for a connected plat closure, with explicit genericity hypotheses.

The merge is an equality of **closed traces/brackets** with a projector on one
cable. It is not an unqualified operator equality replacing 2m projectors by
a projector on all 2mn strands. Six-strand instances are covered by the
existing arbitrary-strand statements. Topological bridge-sphere and branched
cover identification are external to this algebraic formalization.

### Phase 2: compute and formally check the Riley algebra

1. `aj/riley.py` supplies validated input normalization, the full matrix word,
   exact Q-factorization and a reproducible census with explicit provenance.
2. `lean/JonesRec/Character/Riley.lean` defines the Schubert word and matrix
   relator. `RileyData.lean` proves that its executable coefficient evaluator
   computes this word over every commutative ring.
3. `RileyChecks.lean`, generated by `lean/gen/riley_checks.py`, checks actual
   words, displayed polynomial identities, degrees and relator equivalences
   for the complete census plus the trefoil and figure-eight controls.
4. `lean/gen/riley_factors.py` generates modular irreducibility certificates
   using the existing `Ore/Rabin.lean` and `Ore/CertFp.lean`. These check the
   characteristic polynomial, Frobenius chain and inverse witnesses before
   transferring irreducibility to Z and Q by Gauss's lemma. A factorization
   product alone is not an irreducibility proof. `CompanionCertificate.lean`
   proves the companion characteristic-polynomial identity over any field;
   this permits small-prime certificates without LU interpolation. The
   second generator command below selects that method for the remaining
   nine-crossing factors. For 9_19, 9_21 and 9_27 the generator now uses
   `RabinQuotient.lean`: Frobenius identities in the polynomial quotient,
   verified by `CoefficientCertificate.lean` using integer coefficient
   lists. This avoids the expensive concrete matrix products. See the execution report for
   the exact set of completed kernel checks.
5. `RileyFamily.lean` defines the Laurent eigenvalue family and proves its
   parabolic specialization. `RileySymmetry.lean` proves the symmetry and
   the scalar/full-relator equivalence for every valid odd Schubert pair.
   `RileyRepresentation.lean` constructs actual SL2 representations from
   roots, over arbitrary commutative rings. `RileyFamilyRepresentation.lean`
   does the same for the eigenvalue family, with a unit eigenvalue and the
   actual family equation. `RileyDegree.lean` proves degree
   (p-1)/2 and a unit leading coefficient for every odd p.
   `RileyIrreducible.lean` proves that roots are units, the meridian pair
   has no nonzero common eigenvector over a domain, and its product trace
   recovers the parameter, so distinct parameters cannot be conjugate.
6. `RepresentationIdeal.lean` uses four matrix-entry variables per generator,
   determinant-one equations and every relator entry. It proves that points
   of this ideal yield representations and that every representation gives
   such a point, with uniqueness for specified generator images.
   `RepresentationEquivalence.lean` proves the full equivalence between
   ring maps from the coordinate quotient to any commutative ring R and
   representations of the presented group in SL(2,R).
7. `TrefoilRewrite.lean`, `Presentations.lean` and `WirtingerQuotient.lean`
   check actual words and construct the seven surjective presentation maps
   described above. This is a concrete certificate route; the full general
   [ORS folding theorem](https://arxiv.org/abs/0904.1856) is not claimed.
8. `IntegralSmith.lean` and `BranchedSmith/` check all nine integral Smith
   forms, including unimodular changes of basis with explicit inverse
   matrices. `SmithCokernel.lean` constructs the actual isomorphisms from
   matrix cokernels to products of cyclic groups. The generated results
   prove each cardinality and cyclicity in eight cases; `BranchedGroups.lean`
   proves the 8_18 cokernel is not cyclic. They do not define the homology
   of a topological branched cover.
9. `SeparableCertificate.lean` and `Separability/` prove squarefreeness for
   all 43 census polynomials using exact Bezout identities. `CensusEntry.lean`
   and the generated `RileyCensus.lean` assemble words, degrees, complete
   irreducible factorizations and squarefreeness into checked rows.
   `CensusGeometry.lean` then gives exactly (p-1)/2 distinct complex
   parabolic parameters per row and constructs their representations.
   `CensusAlgebra.lean` proves that the normalized rational parabolic
   coordinate algebra is reduced and has dimension (p-1)/2. These facts
   do not count full character curves or establish reducedness of the
   full representation scheme.

The later development in §8 and `MULTIPLICITY_PLAN.md` now supplies trace-algebra
quotients, full character curves and several actual peripheral maps. Absolute
irreducibility of the non-torus factors, the remaining generic peripheral
degrees and topological identifications still need proofs. A general ORS
theorem is not implemented by checking seven examples.

### Phase 3: keep the actual annihilator certification obligations

A character-component count alone proves neither an A-polynomial degree nor
Newton polygon boundary slopes. Boundary restriction may identify component
images or have different degrees; the ordinary A-polynomial discards
multiplicities. The AJ connection needs its own hypotheses and normalization.
See [Lê–Zhang](https://arxiv.org/abs/1509.03277) for precise results under
additional assumptions, not a blanket component-count shortcut.

Consequently **do not connect a Riley factor count to automatic order
exclusion** in `aj/certify_minimal.py`. Its former unconditional “MINIMAL
(certified)” verdict was also incorrect: the store's `valid` flag and this
script check finite windows, not all-index annihilation. The repaired command
reports completed exclusions as **conditional, with annihilation unproved**,
and keeps `certified_minimal` false. `mincert.py`, its independent checker
and the format specification use the same explicit conditional scope; a
partial `--orders` run cannot claim complete exclusions. `check_aj.py` and
the pipeline report polynomial comparisons rather than asserting AJ. Tests
cover verdict selection, both certificate paths and partial-check behavior. Retain the existing sound requirements
of `lean/JonesRec/Ore/Minimal.lean`:

1. The specified candidate actually annihilates the independently defined
   sequence, and the sequence's germ is nonzero.
2. The candidate's q=1 specialization preserves its order and has verified
   divisor-degree constraints.
3. Each remaining admissible order is excluded by an applicable right-factor,
   exterior-power, d-curvature or complete-system certificate.

`Ore/StateSequence.lean` and `Ore/HabiroSource.lean` concern actual sequence
identification; they are not named `OreStateSequence.lean` or
`OreHabiroSource.lean`. The existing `Ore/Check/K811/` and
`Ore/Check/DCurv811.lean` contain operator-specific data. Their epsilon
polynomial and d-curvature characteristic polynomial are different objects
from a parabolic Riley polynomial, even if some factor degrees resemble one
another. This work must not silently discharge their annihilation or
remaining minimality hypotheses. `MISTAKES.md` explains why finite residual
windows without a residual recurrence, and ordinary Hankel rank for
variable-coefficient recurrences, cannot fill that gap.

## 5. Reproduction and acceptance criteria

    sage -python aj/riley.py --census --output aj/data/riley_census.json
    sage -python lean/gen/riley_checks.py
    sage -python lean/gen/riley_factors.py --all
    sage -python lean/gen/riley_factors.py --companion --knots 9_1 9_2 9_3 9_4 9_5 9_7 9_8 9_9 9_18 9_19 9_20 9_21 9_26 9_27 9_31
    sage -python aj/test_riley_quotient_lean.py
    sage -python lean/gen/riley_separable.py
    sage -python lean/gen/trefoil_quotients.py
    sage -python lean/gen/wirtinger_quotients.py
    sage -python lean/gen/branched_smith.py
    sage -python lean/gen/riley_census.py
    sage -python -m unittest discover -s aj -p test_riley.py
    sage -python -m unittest discover -s aj -p test_trefoil_quotients.py
    python3 -m unittest discover -s aj -p test_minimality_status.py
    sage -python -m unittest discover -s aj -p test_certify_minimal_status.py
    sage -python -m unittest discover -s aj -p test_certification_scope.py
    python3 lean/gen/check_character.py --memory 16000

Lean validation must compile the added modules and audit the public results
with `#print axioms`. Accept only the standard kernel axioms; no `sorry`,
new axioms, or native-decide trust. Keep external topology, Sage-only results,
and kernel-checked algebra clearly distinguished. The sequential checker
compiles local dependencies and records source hashes and per-module logs in
`lean/.lake/character-check.json`. It bounds each Lean process's memory and
time; large modular certificates can take minutes. The one-hour execution
report records results and remaining work.

`MULTIPLICITY_PLAN.md` repairs the related unsupported multiplicity formula.
A resultant can have additional multiplicity from the degree of a boundary
map, and a specialized characteristic polynomial need not be a minimal
polynomial. `MultiplicityCounterexample.lean` checks a separable quadratic
example with characteristic degree two and minimal degree one.
`FieldMultiplicity.lean` proves, for every finite extension of fields, the identity
`charpoly(multiplication by x) = minpoly(x)^[E:K(x)]`. The continuation adds
`CharacteristicFiltration.lean`, `QuotientMultiplicity.lean` and
`QuotientResultant.lean`: together these prove the complete finite-algebra
formula, including primary thickenings and the Sylvester resultant.
`CyclicMultiplicity.lean` proves equality with the minimal polynomial when
the multiplier generates the actual algebra. These statements hold over any
field; the knot-module and specialization hypotheses remain separate.
The relevant claims in `NOTES.md` are corrected as well.

## 6. One-hour execution report — 2026-10-08

Branch: `newplan`. Requested work window: 08:23:34–09:23:34 UTC
(16:23:34–17:23:34 Asia/Shanghai). Final audit capture: 2026-10-08T09:23:06.351265+00:00.

The algebraic development now contains the complete 43-row two-bridge census,
53 rational-factor certificate sources, 43 separability certificates, seven
explicit surjective presentation maps and nine Smith/cokernel certificates.
General theorems cover Schubert symmetry and degree, actual SL2 representations,
root irreducibility and parameter separation, the coordinate-quotient universal
property, reduced parabolic algebras and their dimension, and the field-degree
contribution to characteristic multiplicity. The old 8_11 trefoil-map claim,
complex-component shortcut and multiplicity-AJ proof claim are withdrawn.

**Validation.** The audit records 134 of 140 Character modules and 137 of 144 total targets. Unverified targets are listed below. 49/53 factor certificates passed.
Every accepted source hash and its printed axiom list is recorded in
[`lean/validation/newplan-2026-10-08.json`](../../lean/validation/newplan-2026-10-08.json).
Accepted checks use no `sorryAx`, native-decide trust or additional axioms.
The checks used Lean 4.32.2; all 22 Python/Sage regression tests passed under
SageMath 10.9.beta7. A real stored trefoil candidate was also processed by
the certificate generator and independent checker: all its order exclusions
passed, while `annihilation_proved` and `certified_minimal` correctly remained
false. Factor certificate generation was checked for exact reproducibility.
A fresh full `lake build` of the entire repository was not run.

The verdict repair covers `certify_minimal.py`, `mincert.py`, its independent
checker and certificate format. Partial `--orders` checks cannot report a
complete exclusion proof. AJ commands now report polynomial comparisons.
No stored operator data was replaced.

A generated subset containing 39 fully verified census rows also compiled, with only standard axioms. The audit JSON records its generator command and source hash.

**Unverified at audit capture:**

- `JonesRec/Character/Factors/K918F0.lean`
- `JonesRec/Character/Factors/K919F0.lean`
- `JonesRec/Character/Factors/K921F0.lean`
- `JonesRec/Character/Factors/K927F0.lean`
- `JonesRec/Character/RileyCensus.lean`
- `JonesRec/Character.lean`
- `JonesRec.lean`

**Remaining mathematics.** Topological identification of the supplied knot
presentations and Seifert matrices is external input. Full character quotients,
absolute component decompositions, peripheral maps and degrees, a general ORS
theorem, and the primary-filtration/resultant theorem still need proofs. The
new field-multiplicity theorem does not supply the missing specialized-module
identification. All-index annihilation and minimality of the stored 8_11
operator, and the proposed AJ conclusion, remain unproved by this work.

## 7. Continued formalization after the one-hour report

The primary multiplicity and resultant obligations listed in the historical
report above are now discharged. Five new modules compile with the repository
options under Lean 4.32.2 and use only `propext`, `Classical.choice` and
`Quot.sound`; the source hashes are recorded in
[`lean/validation/multiplicity-2026-10-08.json`](../../lean/validation/multiplicity-2026-10-08.json).

- `CharacteristicFiltration.lean`: characteristic polynomials multiply along
  invariant subspaces and short exact sequences of finite vector spaces.
- `QuotientMultiplicity.lean`: constructs the exact sequence for `f*g`
  without assuming coprimality, then proves the complete exponent `e*f`.
- `QuotientResultant.lean`: proves compatibility with scalar extension and
  identifies the characteristic polynomial with the actual Sylvester
  resultant. It proves the displayed product of resultants as well.
- `CyclicMultiplicity.lean`: an algebra-generation hypothesis implies
  equality of characteristic and minimal polynomials; recovering the
  original parameter as a polynomial in the multiplier suffices.

These theorems work over any field. They do not construct a peripheral map
or identify a specialized Jones module. Those obligations, the general ORS
theorem and the external topology remain open.

`SpecializationExamples.lean` additionally checks two barriers in the repaired
AJ argument: there is no K-algebra map from all of K(q) to K, and a polynomial
matrix family can keep its characteristic polynomial while its minimal degree
drops from two to one. The latter requires no pole in its entries.

`RegularSpecialization.lean` constructs the positive counterpart: evaluation
on the localization at polynomial denominators nonzero at the chosen point.
Characteristic polynomials commute with this evaluation. A monic companion
matrix over that regular model retains its defining polynomial as both
characteristic and minimal polynomial after specialization, including when
it has repeated factors. No Jones-module identification is assumed or proved.

**Completed validation after continuation.** All 53 irreducibility
certificates, all 43 assembled census rows, `JonesRec.Character` and the
repository entry point now compile. The combined source-hash audit covers
152 of 152 targets (151 Character dependencies and the repository entry
point), with no remaining unverified target in this set. It retains the
unchanged checks from the historical audit and adds every new or changed
source. See
[`lean/validation/continued-2026-10-08.json`](../../lean/validation/continued-2026-10-08.json).
This is direct Lean compilation using cached dependencies, not a fresh full
`lake build` of the repository.

All 53 factor sources regenerate exactly. The new quotient-certificate
test accepts its valid example and rejects three independent corruptions:
the remainder, modulus and integer multiplication identity. The 22 earlier
regression checks remain recorded in the historical audit. No new check
relies on `sorryAx`, native-decision trust or additional axioms.

At that stage, the remaining obligations were mathematical, not unfinished factor checks:
full character quotients and absolute components, specified peripheral
maps and their degrees, general ORS, the external topological
identifications, and all-index annihilation/minimality for the stored 8_11
operator. The generic regular-specialization theorem does not establish
the missing knot-module identification or an AJ statement.


## 8. Broader character-variety and ORS repair (30-minute follow-up)

This follow-up starts at 09:46:55 UTC on 2026-10-08, with a hard stop at
10:16:55 UTC, on branch `newplan`. Its purpose is the full character-variety,
peripheral and multiplicity argument, rather than extending the parabolic
census. The detailed repaired proof and remaining program are in
[`MULTIPLICITY_PLAN.md`](MULTIPLICITY_PLAN.md), §§4–6.

The principal theorem is now a whole family of rigorous special cases of
the finite-algebra formula. For every n>0, the full nonabelian trace algebra
of the chosen T(2,2n+1) presentation has generic eigenvalue algebra

    B_n=C(M)[z]/F_n(z),  rank(B_n)=n,
    F_0=1, F_1=z-1, F_(n+2)=z*F_(n+1)-F_n.

The actual longitude is `lambda=-M^(-4n-2)`. Lean proves that F_n is monic
of degree n and separable, constructs the universal representation over
B_n, evaluates its peripheral word, and proves

    charpoly(mu_lambda)=resultant(F_n,L-lambda)=(L-lambda)^n,
    minpoly(mu_lambda)=L-lambda.

Over C(M), B_n splits into n scalar summands. The longitude does not generate
B_n for n>1. In particular T(2,9) has four distinct nonabelian complex lines
with the same boundary image and norm exponent four; the minimal polynomial
has degree one. This is the missing geometric special case, and it makes
the old norm/minimal-polynomial identification untenable without extra
hypotheses. Lean proves the exact full character trace sets and irreducible
witnesses; the affine-line component/density interpretation is explained
mathematically rather than packaged in a separate component API.

The broader foundations are also proved: all two-generator word traces are
polynomials in three trace coordinates; those coordinates generate the
actual reduced trace algebra; and every group epimorphism induces a
surjective map of trace algebras with the specified kernel quotient. The
Schubert full trace equations identify this algebra with an explicit radical
quotient via the Nullstellensatz.

Three ORS continued-fraction witnesses are checked exactly. Independent
word certificates prove the three group epimorphisms to the trefoil and
that their actual longitudes map to the cube of the target longitude.
For 9_6 and 9_23 the boundary matrix on the trefoil trace line is `-A^-18`.
An infinite family of odd torus epimorphisms is proved as well. The degree
formula uses `[E:K(lambda^d)]`, including signed powers d; it does not equate
the longitude exponent d with the norm multiplicity.

The new two-variable Schubert certificates and their validation are recorded
with the execution audit. The parabolic polynomial is proved to be the exact
`x=2, z=2-u` specialization of the full trace equation. The abelian longitude
is evaluated from its actual word and equals 1.

**Remaining scope.** General ORS still needs a formal tangle/Farey or
free-group construction with its peripheral proof. Absolute irreducibility
and other component boundary degrees for the non-torus curves remain open
here. Knot-label and peripheral-orientation identifications with topology
remain external input. There is still no construction of the required
Jones/skein module comparison, all-index annihilation or minimality of the
stored 8_11 candidate, and no proof of the proposed AJ multiplicity theorem.


**Validation at the stop.** The consolidated audit is
[`lean/validation/broader-final-2026-10-08.json`](../../lean/validation/broader-final-2026-10-08.json).
It covers **182 of 182 imported targets**, with only standard Lean axioms.
It checks current source hashes against successful direct Lean compilations,
retains the unchanged earlier checks, and freshly compiles both entry points.
This is not a fresh full `lake build`. The three peripheral certificates and
three full-curve files regenerate exactly; deliberately false longitude
powers and polynomial word transitions are rejected by Lean.

The full 9_23 trace-curve file is generated but **not verified**: its compilation
exceeded bounded memory during proof elaboration. It is excluded from the
umbrella import. The separate 9_23 group epimorphism, continued-fraction and
longitude-cubing results are verified. The full 9_6 and 8_11 trace-curve files
are included in the successful audit. Absolute irreducibility of their
bivariate factors is not claimed.


### Classical 8_11 CRT and proposed bounds (2026-10-09)

`MULTIPLICITY_PLAN.md`, §§7–8, records the rank-14 classical specialization,
the localized 1+3+10 CRT, and the actual longitude norm. The norm has trefoil
exponent 3, the reduced image exponent 1, and stored operator 401 specializes
with exponent 2 and degree 13. The proposed multiplicity bounds use a
degree-weighted norm B; the earlier unweighted product of source-component
image equations defines a different polynomial. The proposed order bounds
are 12 ≤ 13 ≤ 14 in this example. They remain conjectural for the minimal
Jones recurrence: all-index annihilation, minimality, and the quantum module
comparison remain open here. Generic CRT does not assert splitting at
intersections of character components.


### Boundary-image order theorem formalized (2026-10-09)

The algebraic boundary-image degree/rank chain and generic minimum Ore
order equality are now proved in Lean. The separate finite free Nakayama
basis lift and preservation of the degree of a regular monic relation at
q=1 are proved too. See `MULTIPLICITY_PLAN.md`, §9, and
[`lean/BOUNDARY_ORDER_PROOF.md`](../../lean/BOUNDARY_ORDER_PROOF.md) for the exact
statement and a literature ledger distinguishing proved algebra from
external skein/character identifications. No target bound is postulated as
an axiom. The earlier remaining-scope statements about the minimal Jones
recurrence still apply: knot-specific module comparison, stored 8_11
all-index annihilation, and stored minimality are not established by this
boundary theorem. The stored-operator obligations are explicitly deferred.


### Specialization obstruction and skein applications (2026-10-09)

The concrete cokernel-torsion obstruction is now proved, including the
exact sequence, quotient equivalence, saturation criterion, and natural
comparison between tensor and quotient specialization. Literature-based
skein application theorems use the actual form of the boundary action on
the empty link and the character restriction map. See
[`lean/SKEIN_OBSTRUCTION_PROOF.md`](../../lean/SKEIN_OBSTRUCTION_PROOF.md) and
`MULTIPLICITY_PLAN.md`, §10, for the explicit external inputs. The argument
needs no generic free Ore module for the obstruction. The localized
minimum-order bound still uses the generic Ore presentation, as appropriate
for a statement about Ore order. Neither stored Jones obligation is changed.


### Quantum longitude computation backend (2026-10-09)

`twobridge/quantum_longitude.py` implements exact triangular handle-slide
module reduction, framed-diagram evaluation hooks, and extraction of an
oriented semilinear longitude action from two peripheral slope matrices.
The punctured-disk matching evaluator was repaired and compared exactly
with the independent six-j trefoil evaluation. The actual b(27,17) framed polygons and their first quantum Taylor jet
are now encoded, as detailed in the follow-up below. The untruncated
rank-14 longitude matrix remains uncomputed. See
[`twobridge/QUANTUM_LONGITUDE_STATUS.md`](../../twobridge/QUANTUM_LONGITUDE_STATUS.md)
for the exact remaining input. No quantum lift is inferred just from the
classical matrix or the local TL category isomorphism.

Follow-up: `twobridge/le_geometry.py` now compiles rational 3D knot and
peripheral push-off diagrams in this presentation. SnapPy identifies the
complement as 8_11; peripheral linking numbers are checked to be 0 and 1.
The first full slide row and first-order framing/reduction are now
computed. Higher full slide rows and the untruncated matrix remain unfinished. `aj/k811_longitude_matrix.py` exports the exact classical
14-by-14 matrices in both orientations, with an independent SnapPy rational
fiber audit. The raw stored/Lean forward convention has trefoil factor
`L+M^6`; the earlier `M^6*L+1` comparison reverses the L powers.


## Quantum longitude follow-up: first jet computed (2026-10-09)

The archived first-jet computation checks the actual rank-14 longitude matrix
modulo (q-1)^2, using q=t^-4 and the outward
boundary orientation L*M=t^-2*M*L. Both peripheral framings and the reduced
Jones normalization are calibrated. The generic semilinear inverse identity
and generic annihilation by stored operator 401 hold through first order.
The database coefficients use x_store=q^(N-1), so their Q=q^N conversion
is e -> e-j. The first-order Krylov defect has rank one at M=2, proving
generic boundary cyclic rank at least 13 and at most 14; exact rank 13
and all-q Jones annihilation/minimality remain unproved.

The full quantum slide row r_0 has 6471 terms, leading term -t^143*y^14,
and the expected full degree-14 character specialization. The untruncated
longitude matrix and higher full slide rows remain unfinished. See
`twobridge/QUANTUM_LONGITUDE_STATUS.md` for artifacts, exact checks, and
the contraction limits encountered.
