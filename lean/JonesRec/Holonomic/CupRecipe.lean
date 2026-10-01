import JonesRec.Holonomic.MetricRecipe

/-! An explicit mixed-source compiler recipe for each actual cup summand. -/
namespace JonesRec.Holonomic.CupRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe MetricRecipe PlatMixedFactors
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def recipe (n a b k : AffineIndex r) (ρ : Index r) : Data r :=
  product [thetaRecipe a (constant 0) a ρ, thetaRecipe n n (constant 0) ρ,
    FactorialRecipe.loopInv (residue (constant 0) ρ),
    RecoupleRecipe.recipe a n b n a (constant 0) k ρ,
    FactorialRecipe.loop (residue b ρ), thetaInvRecipe a n b ρ, thetaInvRecipe b n a ρ]

theorem recipe_compiled (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (n a b k : AffineIndex r) (ρ x : Index r)
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (h1 : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h2 : Engine.adm (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true) :
    compiled (A^2) (recipe n a b k ρ) x =
      PlatProperFlat.cupSlotSummand A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        ((a.eval (AffineIndex.residuePoint 2 ρ x)).toNat,
         (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat) (k.eval x) := by
  let N := (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat
  let X := (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
  let Y := (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
  have hzero : 0 ≤ (constant 0 : AffineIndex r).eval (AffineIndex.residuePoint 2 ρ x) := by simp
  have hz : ((constant 0 : AffineIndex r).eval (AffineIndex.residuePoint 2 ρ x)).toNat = 0 := by simp
  have hX0X : Engine.adm X 0 X = true := by rw [Engine.adm_iff]; omega
  have hXX0 : Engine.adm X X 0 = true := by rw [Engine.adm_iff]; omega
  have hNN0 : Engine.adm N N 0 = true := by rw [Engine.adm_iff]; omega
  have hNX_Y : Engine.adm N X Y = true := by rw [Engine.adm_iff] at h2 ⊢; dsimp [N,X,Y]; omega
  have ht1 := theta_compiled_actual A a (constant 0) a ρ x ha hzero ha (by simpa only [hz] using hX0X)
  have ht2 := theta_compiled_actual A n n (constant 0) ρ x hn hn hzero (by simpa only [hz] using hNN0)
  have hl0 := loopInv_compiled_actual A hq (constant 0) ρ x hzero
  have hr := RecoupleRecipe.recipe_compiled A hq a n b n a (constant 0) k ρ x
    ha hn hb hn ha hzero h1 hNX_Y (by simpa only [hz] using hXX0) (by simpa only [hz] using hNN0)
  have hl := loop_compiled_actual A hq b ρ x hb
  have hi1 := thetaInv_compiled_actual A a n b ρ x ha hn hb h1
  have hi2 := thetaInv_compiled_actual A b n a ρ x hb hn ha h2
  simp only [recipe, product_compiled, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, ht1, ht2, hl0, hr, hl, hi1, hi2, hz]
  simp only [PlatProperFlat.cupSlotSummand, Engine.Plat.wE, Engine.Plat.dY,
    div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms recipe_compiled
end
end JonesRec.Holonomic.CupRecipe
