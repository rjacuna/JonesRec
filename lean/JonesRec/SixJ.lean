import Mathlib

/-!
# The 6j inverse relation, for every colour

The engine's braid generator is built on one identity.  Writing `F y e` for the recoupling coefficient
`{x n y ; n z e}` between the two ways of fusing three colour-`n` strands between outer labels `x` and `z`, and

* `w e = θ(x,e,z) * θ(n,n,e) / Δ e`  for the `e`-channel,
* `D y = Δ y / (θ(x,n,y) * θ(y,n,z))`  for the `y`-channel,

the identity is `(∑ e, F y e * w e * F y' e) * D y' = if y = y' then 1 else 0`.  `skein/test_identities_exact.py`
checks it over `ℚ(A)` for finitely many colours and label pairs; here it is proved for all of them at once.

## What is assumed, and what is proved

Assumed, as published Kauffman–Lins theory (KL ch. 9), and *not* rebuilt here:

* the recoupling theorem — the two fusion trees are bases of the same space and `F` is the change of basis;
* the bubble identity — each basis is orthogonal for the network pairing, with the squared norms
  `θ(x,n,y) * θ(y,n,z) / Δ y` and `θ(x,e,z) * θ(n,n,e) / Δ e` that appear above.

Proved here: the identity itself, for every colour and every pair of labels, from those two facts alone.  The
content is that orthogonality plus a change of basis forces the matrix to be inverted by its weighted transpose,
which is the reason the engine may treat `w` and `D` as the inverse recoupling and why `σ₂` is correct.
-/

namespace JonesRec

open Finset

variable {K V Y E : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- The published input: two orthogonal bases of one space, and the recoupling matrix between them. -/
structure Recoupling (K V Y E : Type*) [CommRing K] [AddCommGroup V] [Module K V]
    [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] where
  /-- The network pairing: gluing two trees along their boundary and evaluating the resulting closed diagram. -/
  pair : V →ₗ[K] V →ₗ[K] K
  /-- The fusion tree that joins the outer labels through a middle label `y`. -/
  vY : Y → V
  /-- The fusion tree that fuses the two adjacent strands first, through a channel `e`. -/
  vE : E → V
  /-- `θ(x,n,y) * θ(y,n,z) / Δ y`, the value of the `y`-tree glued to itself. -/
  normY : Y → K
  /-- `θ(x,e,z) * θ(n,n,e) / Δ e`, the value of the `e`-tree glued to itself. -/
  normE : E → K
  /-- The recoupling coefficients `{x n y ; n z e}`. -/
  F : Y → E → K
  /-- The bubble identity for the `y`-trees: distinct middle labels pair to zero. -/
  orthY : ∀ y y', pair (vY y) (vY y') = if y = y' then normY y else 0
  /-- The bubble identity for the `e`-trees. -/
  orthE : ∀ e e', pair (vE e) (vE e') = if e = e' then normE e else 0
  /-- The recoupling theorem: one basis expanded in the other. -/
  expand : ∀ y, vY y = ∑ e, F y e • vE e

variable (d : Recoupling K V Y E)

/-- Pairing two `y`-trees after expanding both in the `e`-basis. -/
private theorem pair_expand (y y' : Y) :
    d.pair (d.vY y) (d.vY y') = ∑ e, d.F y e * d.normE e * d.F y' e := by
  rw [d.expand y, d.expand y', map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single x]
  · simp only [map_smul, LinearMap.smul_apply, d.orthE x x, smul_eq_mul, if_true]
    ring
  · intro e _ hex
    simp only [map_smul, LinearMap.smul_apply, d.orthE e x, if_neg hex, smul_eq_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- **The 6j inverse relation.**  The recoupling matrix is inverted by its transpose weighted by the two families of
norms -- for every colour and every pair of labels. -/
theorem sixj_orthogonality (y y' : Y) :
    ∑ e, d.F y e * d.normE e * d.F y' e = if y = y' then d.normY y else 0 := by
  rw [← pair_expand d y y', d.orthY y y']

/-- The same identity in the shape the engine uses, with `D` the reciprocal of the `y`-norm:
`(∑ e, F y e * w e * F y' e) * D y' = δ y y'`. -/
theorem sixj_inverse (D : Y → K) (hD : ∀ y, d.normY y * D y = 1) (y y' : Y) :
    (∑ e, d.F y e * d.normE e * d.F y' e) * D y' = if y = y' then 1 else 0 := by
  rw [sixj_orthogonality d y y']
  by_cases h : y = y'
  · subst h; simpa using hD y
  · simp [h]

end JonesRec

-- No `sorry` above: these print only Lean's three standard axioms.
#print axioms JonesRec.sixj_orthogonality
#print axioms JonesRec.sixj_inverse
