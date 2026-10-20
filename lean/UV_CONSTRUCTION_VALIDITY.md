# U/V construction from valid marked diagrams

This argument assumes the supplied relative diagrams represent the specified
peripheral insertions and slide pairs, with their boundary ordering, orientation
and framing data. It does not assume the computed U or V is correct. A valid
unmarked knot diagram alone does not identify the peripheral slopes. Lê's basis
and slide presentation remain the named geometric input under the agreed trust
boundary. The target here is the constructive algebra after that input.

## Construction and correctness argument

1. **Relative TL evaluation.** Resolve each finite diagram in the TL category.
   Cup, cap, crossing and reassociation maps act on fusion-tree coordinates.
   The TL matching/tensor isomorphism permits the tensor implementation to
   represent the same morphism; it is not a substitute for proving that each
   runtime local formula is the specified map. The generic label/parity and
   denominator conditions must hold throughout. Linearity then proves that
   sparse coefficient accumulation evaluates the composite diagram. Changing
   event scheduling or worker ownership changes only the order of finite sums.

2. **The common cut and fusion.** Cut at `block_loop` and evaluate both halves,
   using the reversed relative traversal for the second half. Require identical
   boundary colors. Reassociation into the same fused basis uses the TL 6j
   identities. Distinct destinations add. Gluing is bilinear, not a Hermitian
   pairing: no complex conjugation of the right coefficient is performed.
   Orthogonality kills pairs of different states. Bubble elimination gives the
   norm of a state as the product of its vertex theta factors divided by the
   corresponding edge Delta factors, with external normalization
   Delta(2b)/theta(a,a,2b). This is the shape of `run.fused_norm`; matching every
   vertex/edge in the runtime's indexed tree remains a Lean obligation.

3. **Channel weights and inserted loops.** Let L_s and R_s be the two half
   coefficients, N_s the normalized tree norm, and c(s) the channel around the
   marked block. The runtime computes

   w_c = sum_{s : c(s)=c} L_s R_s N_s,
   m_j = sum_c w_c lambda_c^j,
   lambda_c = -(A^(2c+2) + A^(-2c-2)).

   The TL meridian-loop eigenvalue theorem identifies lambda_c with the action
   of one inserted loop on that channel. Orthogonality and bilinearity imply
   m_j equals the closure with j inserted loops. The grouping by c is only a
   finite-sum regrouping. Two states with the same c must both contribute; one
   cannot overwrite the other. `Gluing.moment_is_closure` now proves this
   implication for arbitrary finite states/channels, from explicit diagonal
   pairing and loop-action identities. `Gluing.framed_moment` proves the carried
   framing scalar is applied once to the closed value.

4. **Character descent.** `descent.descend` first requires a Laurent denominator
   and the stated exponent lattice. Write z=A^2 u^2 and w=A^2 v^4. Its exponent
   adjustment e -> e-2i-2j rewrites A^e u^(2i) v^(4j) as
   A^(e-2i-2j) z^i w^j. Weyl invariance identifies coefficients under independent
   inversions z->z^-1 and w->w^-1. Each orbit becomes a product of polynomials
   in x=-(z+z^-1), y=-(w+w^-1). For n>0, the signed Chebyshev polynomial gives
   z^n+z^-n; at n=0 the orbit contributes 1, not 2. The recurrence used by the
   runtime is C_0=2, C_1=-x, C_{n+1}=-x C_n-C_{n-1}, with the separate zero
   orbit convention. Thus the resulting polynomial denotes the same moment.
   The full exponent-lattice/Weyl-group dictionary proof is not yet in Lean.

5. **Slide reduction.** For every degree that can be reached, use an independently
   evaluated valid slide row of that degree. Normalize its nonzero leading
   coefficient. Subtracting the input's leading coefficient times this monic
   row strictly lowers degree. Thus reduction terminates, differs from the
   original insertion only by a linear combination of slide relations, and
   has degree below the basis rank. There is no multiplication of arbitrary
   slide relations by y: this is a module quotient. These facts are proved in
   `SlideReduction`, `RowNormalization`, and `Columns`.

6. **U/V columns and framing.** The j-th column is the coefficient vector of
   the reduced polynomial for the j-th basis insertion. Lê's basis equivalence
   makes these coordinates unique. The final framing scalar may be applied to
   the vector after reduction because the coordinate map is linear; this does
   not require the quotient to be an algebra. `PeripheralColumns` and
   `FramedColumns` prove these statements, conditional on the input diagram's
   evaluated meaning. Apply the same theorem separately to the U and V slope
   diagrams, with each slope's own framing/orientation. Any `mirror_A`
   substitution must be transported before identifying the target convention.

Consequently, once steps 1–4 and the diagram/framing identifications are fully
linked to the production code, the matrices are exactly the two specified
peripheral insertion operators. This conclusion does not assert that either
matrix alone is the sequence's forward shift E. Extracting and normalizing the
semilinear E-action, with Q multiplication by q^n and EQ=qQE, is the next stage.

## Current Lean boundary

Proved: finite frontier/scheduling identities, the abstract diagonal gluing and
channel-moment calculation, scalar framing placement, terminating slide
reduction, and basis-coordinate assembly. Still required: the production local
TL/6j identities and full indexed-tree norm, loop-eigenvalue instantiation,
character descent and exact geometric framing/convention bindings. The
existing TL isomorphism is a reusable ingredient; its existence alone does not
discharge these connections. No complete U/V correctness claim is made yet.

## Scalar bridges added in the next implementation step

`CharacterDescent.lean` proves the signed Chebyshev recurrence and its
reciprocal-variable evaluation, the two-variable product, finite sums of such
orbits, and the exact exponent-lattice transport. The dictionary-to-orbit
partition of an arbitrary accepted Laurent polynomial is still required.
`IntegerRecoupling.lean` matches theta (using nonnegative integer arms), the
regular delta factorial ratio, and the runtime's per-summand normalization to
`Engine.recouple`, including the precise tetrahedron label permutation. The
loop scalar specializes to negative `Engine.casimir`. These are scalar
identities, not a proof that the arbitrary production tree has that geometric
loop action. Generic affine factorial grouping and its regular specialization
must still be tied to these integer formulas.

`Framing.lean` proves scalar combination, cancellation and inversion under
A -> A^-1. It does not infer the geometric writhe or orientation from a diagram.
The corresponding exact Sage tests cover five recoupling instances, twenty
Weyl-orbit descent instances and three malformed-input rejections.

A relevant scope difference remains: the existing `recouple_of_TL_tet` and
`recouple_tensor` endpoint theorems cover the table with three equal external
colors. Production `generic.recouple` accepts more general external labels.
The arbitrary-label tetrahedron infrastructure is reusable, but the general
local change-of-basis theorem and its iteration over the runtime's indexed tree
still need to be supplied. This is not discharged by the scalar formula match.

## General native TL tree proof now implemented

`TL/GeneralTrees.lean` removes the equal-colour restriction for the local trees.
It derives both Gram formulas and the mixed tetrahedron pairing from the actual
TL morphisms, and proves the target family spans the projected generated
space. `TL/GeneralRecoupling.lean` therefore derives local recoupling for
independent x,b,c, with target-norm regularity explicit. The equality extends
through any linear surrounding tangle and to weighted sums of source states.
`TL/FusionDerivation.lean` proves soundness of finite weighted compositions of
these moves, without a constructor that simply assumes the desired equality.

This closes the native arbitrary-colour local recoupling gap described above.
It does not yet connect every serialized production tree index or full
product-of-vertices normalization to this proof, nor remove the remaining
native-to-affine-scalar specialization and character-grouping obligations.

## Completed finite-tree induction and gluing layer

The full shape induction is now implemented. `BinaryFusionTree.eval_gram`
computes the Gram operator recursively. `FusionShape.eval_orthogonal` proves
that different admissible labellings of a fixed binary shape are orthogonal;
`FusionShape.rooted_pairing` computes the complete fixed-root Gram matrix.
`FusionShape.norm_eq_vertex_product` identifies the recursive norm with the
product of vertex factors. These are consequences of local TL identities,
not assumed whole-tree pairing data.

`tree_gluing_correct` and `fusion_and_gluing` now give weighted closure directly
for the resulting native TL trees; `tree_expansion_unique` supplies uniqueness
when their computed norms are nonzero. This closes the native finite-tree
induction obligation. Relating production tuple slices and its scalar
normalization to these definitions remains a separate implementation bridge.
Validation: 32 modules in the dedicated graph pass with no nonstandard axioms;
see `validation/general-trees-2026-10-20.json`.
