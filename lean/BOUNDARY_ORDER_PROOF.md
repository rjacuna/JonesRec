# Boundary image order theorem and source ledger

Status: 2026-10-09, branch `newplan`. The algebraic degree/order theorem below
is proved in Lean. Its conclusion is not an imported axiom. The separate
identification of the boundary generator with a minimal colored Jones
annihilator is outside this result; stored operator 401 is not asserted to
annihilate the Jones sequence or to be minimal.

## Statement

Let R be a DVR at q=1, with fraction field F and residue field k. Work after
localizing the meridian variable, so that k contains the rational meridian
field. Let S be a finite free regular skein module, and let N be the image
of the boundary action on its distinguished vector. Write E=k⊗_R S, with
its classical algebra structure, and let λ∈E be the longitude. The image
N is a finite free R-module, since it is a submodule of a finite free
module over a PID.

The specialized boundary action onto k⊗_R N is a cyclic k[L]-presentation.
Write its monic kernel generator as g. The comparison map k⊗_R N→E must
send the image of p(L) to p(λ). Define

    A = minpoly_k(λ),   B = charpoly_k(multiplication by λ on E).

Then

    deg_L A ≤ deg_L g = rank_R N ≤ dim_k E = deg_L B.

If the generic Ore action onto F⊗_R N has monic minimum kernel generator
G of order d, then

    d = deg_L g = rank_R N.

These are statements about the boundary action. They do not identify G
with a Jones recurrence merely because both live in the quantum torus.
For reduced E, A is the reduced longitude image equation. B is the norm,
with field degrees included; a product of reduced image equations with
one copy for each source component is generally a different polynomial.
The theorem includes every factor, including the abelian L−1 factor;
removing that factor and adding one requires the corresponding additional
normalization and multiplicity statements.

## Proof and formal implementations

1. Tensor right exactness applied to the surjection T→N gives
   ker(k⊗T→k⊗N)=image(k⊗ker(T→N)). This does not assert an injection
   k⊗N→k⊗S. See `BoundaryOrder.specialized_image_kernel`.
2. The cyclic presentation identifies k⊗N with k[L]/(g). The power basis
   has size deg g; finite free base change gives deg g=rank_R N.
   See `cyclicQuotientEquiv` and `degree_eq_finrank_of_cyclic_presentation`.
3. The commuting comparison sends g to g(λ)=0, hence A divides g.
   See `classical_dvd`. The inclusion N⊂S bounds rank N by rank S.
   See `degree_rank_bounds` and `degree_norm_bounds_over_pid`.
4. The characteristic polynomial of an endomorphism has degree dim E.
   See `degree_norm_bounds`.
5. Over the generic coefficient field, Ore right division by G spans the
   cyclic image by 1,L,…,L^(d−1). Minimum order makes those vectors
   independent. `Ore.cyclicImageEquiv` constructs the resulting linear
   equivalence, and `Ore.minimum_order_eq_finrank` proves d=dim_F(F⊗N).
   `boundary_generator_order_bounds` combines this with steps 1–4.
6. The specialized power basis lifts to a basis of N by Nakayama. In the
   finite free case used here, `LocalCyclicBasis.lean` proves this through
   the determinant criterion: the residue coordinate matrix has nonzero
   determinant, so its lifted determinant is a unit. `liftOrbitBasis`
   constructs the lifted basis, `liftOrbitBasis_apply` identifies its
   vectors, and `generic_orbit_basis` gives their generic base change.
   The formal API takes the reduced basis criterion as a nonzero residue
   determinant; it does not yet package the canonical Ore orbit and its
   residue presentation into a single knot-specific construction.

The lifted orbit basis also yields a regular monic relation of degree d:
express L^d·1 in that basis. Specialization preserves its leading
coefficient 1. `Ore.classicalSpecialization_degree` proves degree
preservation; `specialized_relation_eq_generator` proves that a regular
monic relation of this degree which specializes into the image kernel
specializes to g itself. Construction of this relation from a specific
skein action remains an application of the general result.

The square of module maps commutes. Passing to kernels at the ambient S
corner can enlarge the specialized kernel because k⊗N→k⊗S can have a
kernel. This explains A|g without assuming ambient specialization is
injective or that classical longitude multiplication is cyclic on E.

## Ore and q=1 conventions

The existing development `Ore/Skew.lean`, `Ore/Ann.lean`, and
`Ore/QShift.lean` supplies skew multiplication, right division and minimum
annihilator theory. `Ore/CyclicOrder.lean` proves the order/dimension
comparison. No q-holonomicity theorem is used to assume that comparison.

The repository convention is EQ=qQE. The user's QE=qEQ convention is the
inverse-q presentation; `QWeyl.Q_mul_E` verifies it explicitly.
`Ore/ClassicalSpecialization.lean` constructs the coefficient ring map
when the twist becomes trivial in the residue field. The existing
`Ore/GaussQ.lean` already constructs the concrete regular q=1 specialization
`eps`, with target Q(x)[L], and proves `coeff_eps`. The meridian x remains
an indeterminate. No numerical sequence f_n(1) is used to define an
independent meridian action.

## Literature ledger

The following are paraphrases with their hypotheses retained, not claims
that these papers contain the degree sandwich above.

| Source and location | Statement used and scope |
| --- | --- |
| [Garoufalidis–Lê, A survey of q-holonomic functions](https://arxiv.org/pdf/1601.07487), q-Weyl algebra/module definitions | q-shift and multiplication operators obey the q-commutation relation; annihilators are left ideals. This fixes the accepted q-holonomic framework, not the new order bound. |
| [Lê, The colored Jones polynomial and the A-polynomial of knots](https://arxiv.org/pdf/math/0407521), §5.7, Theorem 2; Corollary 5.8 | For two-bridge b(p,m), the skein module is free over C[t±1,x] on 1,y,…,y^((p−1)/2); its classical specialization is the reduced character algebra. This is an external topological input, not constructed in the new Lean files. |
| [Lê–Tran, On the AJ conjecture for knots](https://arxiv.org/pdf/1111.5258), §3.2 | The skein specialization first identifies with the universal character algebra; reduction gives the character-variety coordinate ring. Two-bridge character algebras are reduced. The parameter/sign convention must be matched. |
| Lê–Tran, §3.4; Lemma 3.4 | The indicated localization at t+1 is a DVR. With finite generation and surjectivity of the specialized boundary map, Nakayama gives surjectivity of the localized quantum boundary map. Ambient surjectivity is a hypothesis of that statement; our map onto its image is surjective by definition. |
| [Stacks, Nakayama, tag 00DV](https://stacks.math.columbia.edu/tag/00DV) | For a finite module and an ideal in the Jacobson radical, generators modulo the ideal lift to generators. Applied to a finite free local module and a reduced basis, the lifted vectors form a basis. The finite free determinant version is proved directly in Lean here. |
| [Stacks, tensor right exactness, tag 00CV](https://stacks.math.columbia.edu/tag/00CV) | Tensoring an exact sequence ending in a surjection preserves exactness at the last two terms. It does not preserve the initial injection in general. Lean uses `lTensor_exact`. |
| [Stacks, Lemma 15.22.11, tag 0549](https://stacks.math.columbia.edu/tag/0549) | A finite torsion-free module over a PID is finite free. Lean supplies freeness of the image submodule through `FreeModule.PID`. |
| [Boden–Curtis](https://arxiv.org/pdf/1208.0357), §§3.1–3.2 and Corollary 3.1 | Their classical hat-A counts boundary restriction degrees, giving the norm multiplicities used in our B. It supplies neither a colored Jones recurrence argument nor a skein-module comparison. |

Lê's Theorem 1(a) and Proposition 6.1 already supply a two-bridge upper
order bound, with Corollary 6.2 passing from peripheral to Jones recurrence.
Lê–Tran's Proposition 3.5 and Corollary 3.6 use stronger boundary
surjectivity hypotheses. Their peripheral B notation must not be confused
with the norm B in this document. None of these citations is being used as
an axiom asserting our two-sided degree chain or establishing its novelty.

At skein parameter +1, a spin/sign change is needed to use the usual −1
character-algebra identification; see [Barrett](https://arxiv.org/pdf/gr-qc/9512041).
This convention is part of the external knot interpretation, not silently
identified with the formal coefficient parameter q.

## Trust boundary and deferred work

All four new Lean files prove their statements using only `propext`,
`Classical.choice`, and `Quot.sound`. They introduce no axioms or `sorry`.
The target degree bound is a theorem under explicit algebraic structural
hypotheses, not an assumed certificate. Literature supplies the intended
skein/character interpretation; this interpretation and the canonical
boundary actions have not been instantiated as Lean objects for a knot.

The present verification does not formalize the stronger factorwise upper
divisibility g|B, identify the generic boundary generator with the minimal
Jones recurrence, or prove all-index annihilation/minimality of the stored
8_11 operator. Those are separate obligations. In particular the numerical
12≤13≤14 example remains a comparison with the stored candidate until the
last two obligations are completed, as requested.


## Follow-up: obstruction and literature-based skein application

`Character/SpecializationObstruction.lean` now proves the explicit torsion
obstruction sequence. `Character/SkeinBoundaryApplication.lean` applies it
and the degree/order bounds to the boundary action on an empty-link vector,
with the external localization and skein/character identifications stated
as parameters. See [`SKEIN_OBSTRUCTION_PROOF.md`](SKEIN_OBSTRUCTION_PROOF.md)
for the exact application scope and the distinction between a polynomial
Ore model and the full boundary skein algebra.
