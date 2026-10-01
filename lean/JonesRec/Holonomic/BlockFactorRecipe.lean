import JonesRec.Holonomic.CupRecipe

/-! Construct the factorial part of an actual crossing block, including
both recoupling kernels and all metric weights. The twist phase is handled
separately by TwistRecipe with its exact A/A² normalization. -/
namespace JonesRec.Holonomic.BlockFactorRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe MetricRecipe PlatProperAtoms
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def natAt (a : AffineIndex r) (ρ x : Index r) : ℕ :=
  (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat

def recipe (a n z y y' e s t : AffineIndex r) (ρ : Index r) : Data r :=
  product [RecoupleRecipe.recipe a n y n z e s ρ,
    thetaRecipe a e z ρ,thetaRecipe n n e ρ,FactorialRecipe.loopInv (residue e ρ),
    RecoupleRecipe.recipe a n y' n z e t ρ,
    FactorialRecipe.loop (residue y' ρ),thetaInvRecipe a n y' ρ,thetaInvRecipe y' n z ρ]

theorem recipe_compiled (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (a n z y y' e s t : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (hz : 0 ≤ z.eval (AffineIndex.residuePoint 2 ρ x))
    (hy : 0 ≤ y.eval (AffineIndex.residuePoint 2 ρ x))
    (hy' : 0 ≤ y'.eval (AffineIndex.residuePoint 2 ρ x))
    (he : 0 ≤ e.eval (AffineIndex.residuePoint 2 ρ x))
    (h1 : Engine.adm (natAt a ρ x) (natAt n ρ x) (natAt y ρ x) = true)
    (h2 : Engine.adm (natAt y ρ x) (natAt n ρ x) (natAt z ρ x) = true)
    (h3 : Engine.adm (natAt a ρ x) (natAt n ρ x) (natAt y' ρ x) = true)
    (h4 : Engine.adm (natAt y' ρ x) (natAt n ρ x) (natAt z ρ x) = true)
    (h5 : Engine.adm (natAt a ρ x) (natAt e ρ x) (natAt z ρ x) = true)
    (h6 : Engine.adm (natAt n ρ x) (natAt n ρ x) (natAt e ρ x) = true) :
    compiled (A^2) (recipe a n z y y' e s t ρ) x =
      recoupleProperSummand A (natAt a ρ x) (natAt n ρ x) (natAt y ρ x)
        (natAt n ρ x) (natAt z ρ x) (natAt e ρ x) (s.eval x) *
      Engine.Plat.wE A (natAt a ρ x) (natAt n ρ x) (natAt z ρ x) (natAt e ρ x) *
      recoupleProperSummand A (natAt a ρ x) (natAt n ρ x) (natAt y' ρ x)
        (natAt n ρ x) (natAt z ρ x) (natAt e ρ x) (t.eval x) *
      Engine.Plat.dY A (natAt a ρ x) (natAt n ρ x) (natAt z ρ x) (natAt y' ρ x) := by
  have h2' : Engine.adm (natAt n ρ x) (natAt z ρ x) (natAt y ρ x) = true := by
    rw [Engine.adm_iff] at h2 ⊢; omega
  have h4' : Engine.adm (natAt n ρ x) (natAt z ρ x) (natAt y' ρ x) = true := by
    rw [Engine.adm_iff] at h4 ⊢; omega
  have h5' : Engine.adm (natAt a ρ x) (natAt z ρ x) (natAt e ρ x) = true := by
    rw [Engine.adm_iff] at h5 ⊢; omega
  have hr1 := RecoupleRecipe.recipe_compiled A hq a n y n z e s ρ x ha hn hy hn hz he h1 h2' h5' h6
  have hr2 := RecoupleRecipe.recipe_compiled A hq a n y' n z e t ρ x ha hn hy' hn hz he h3 h4' h5' h6
  have ht1 := theta_compiled_actual A a e z ρ x ha he hz h5
  have ht2 := theta_compiled_actual A n n e ρ x hn hn he h6
  have hl1 := loopInv_compiled_actual A hq e ρ x he
  have hl2 := loop_compiled_actual A hq y' ρ x hy'
  have ht3 := thetaInv_compiled_actual A a n y' ρ x ha hn hy' h3
  have ht4 := thetaInv_compiled_actual A y' n z ρ x hy' hn hz h4
  simp only [recipe, product_compiled, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, hr1, hr2, ht1, ht2, hl1, hl2, ht3, ht4]
  simp only [Engine.Plat.wE, Engine.Plat.dY, div_eq_mul_inv, mul_inv_rev, natAt]
  ring

#print axioms recipe_compiled
end
end JonesRec.Holonomic.BlockFactorRecipe
