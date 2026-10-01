import JonesRec.Holonomic.TetrahedronRecipe

/-! A constructed mixed compiler recipe for each admissible actual 6j
summand, after residue refinement. -/
namespace JonesRec.Holonomic.RecoupleRecipe
open FactorialRecipe PlatResidueRecipe PlatMixedFactors PlatProperAtoms
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def residue (a : AffineIndex r) (ρ : Index r) : AffineIndex r :=
  ⟨a.eval ρ,fun i => 2*a.coeff i⟩

theorem residue_eval (a : AffineIndex r) (ρ x : Index r) :
    (residue a ρ).eval x = a.eval (AffineIndex.residuePoint 2 ρ x) := by
  rw [AffineIndex.eval_residuePoint]
  simp [residue, AffineIndex.eval, AffineIndex.linear, Finset.mul_sum, mul_assoc]

theorem compiled_mul (v : K) (D E : Data r) (x : Index r) :
    compiled v (mul D E) x = compiled v D x * compiled v E x := by
  simp only [compiled_eq_value, mul_value]

theorem loop_compiled_actual (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (a : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    compiled (A^2) (FactorialRecipe.loop (residue a ρ)) x =
      Engine.loop A (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat := by
  rw [FactorialRecipe.loop_compiled, residue_eval, loop_eq_mixed A _ (qfac_ne_zero_all A hq _)]
  simp only [Int.toNat_of_nonneg ha]

def recipe (a b i c d j k : AffineIndex r) (ρ : Index r) : Data r :=
  mul (mul (mul (TetrahedronRecipe.actualRecipe a d i c b j k ρ)
    (FactorialRecipe.loop (residue j ρ))) (thetaInvRecipe a d j ρ)) (thetaInvRecipe b c j ρ)

theorem recipe_compiled (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (a b i c d j k : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (hi : 0 ≤ i.eval (AffineIndex.residuePoint 2 ρ x))
    (hc : 0 ≤ c.eval (AffineIndex.residuePoint 2 ρ x))
    (hd : 0 ≤ d.eval (AffineIndex.residuePoint 2 ρ x))
    (hj : 0 ≤ j.eval (AffineIndex.residuePoint 2 ρ x))
    (h1 : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat (i.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h2 : Engine.adm (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat (i.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h3 : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat (j.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h4 : Engine.adm (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat (j.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true) :
    compiled (A^2) (recipe a b i c d j k ρ) x =
      recoupleProperSummand A
        (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (i.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (j.eval (AffineIndex.residuePoint 2 ρ x)).toNat (k.eval x) := by
  have h2' : Engine.adm (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat (i.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true := by
    rw [Engine.adm_iff] at h2 ⊢; omega
  have h4' : Engine.adm (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat (j.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true := by
    rw [Engine.adm_iff] at h4 ⊢; omega
  simp only [recipe, compiled_mul]
  rw [TetrahedronRecipe.actualRecipe_compiled A a d i c b j k ρ x ha hd hi hc hb hj h1 h2' h3 h4',
    loop_compiled_actual A hq j ρ x hj,
    thetaInv_compiled_actual A a d j ρ x ha hd hj h3,
    thetaInv_compiled_actual A b c j ρ x hb hc hj h4]
  simp only [recoupleProperSummand, h1, h2, h3, h4, Bool.and_self, if_true,
    div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms recipe_compiled
end
end JonesRec.Holonomic.RecoupleRecipe
