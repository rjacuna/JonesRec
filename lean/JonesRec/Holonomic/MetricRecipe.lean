import JonesRec.Holonomic.RecoupleRecipe

/-! Constructed mixed-source recipe for the actual comb-path metric.
The recipe has one theta and one inverse loop per cable, independent of color. -/
namespace JonesRec.Holonomic.MetricRecipe
open FactorialRecipe PlatResidueRecipe RecoupleRecipe PlatMixedFactors
open Engine Engine.Plat
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def evaluatedPath (p : List (AffineIndex r)) (ρ x : Index r) : List ℕ :=
  p.map fun a => (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat

theorem evaluatedPath_lab (p : List (AffineIndex r)) (ρ x : Index r) (m : ℕ) :
    lab (evaluatedPath p ρ x) m =
      ((p.getD m (constant 0)).eval (AffineIndex.residuePoint 2 ρ x)).toNat := by
  unfold lab evaluatedPath
  have hz : ((constant 0 : AffineIndex r).eval (AffineIndex.residuePoint 2 ρ x)).toNat = 0 := by simp
  rw [← hz, List.getD_map]

def recipe (n : AffineIndex r) (L : ℕ) (p : List (AffineIndex r)) (ρ : Index r) : Data r :=
  product ((List.range L).map fun m =>
    mul (thetaRecipe (p.getD m (constant 0)) n (p.getD (m+1) (constant 0)) ρ)
      (FactorialRecipe.loopInv (residue (p.getD (m+1) (constant 0)) ρ)))

theorem loopInv_compiled_actual (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (a : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x)) :
    compiled (A^2) (FactorialRecipe.loopInv (residue a ρ)) x =
      (Engine.loop A (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat)⁻¹ := by
  rw [FactorialRecipe.loopInv_compiled, residue_eval,
    loop_inv_eq_mixed A _ (qfac_ne_zero_all A hq _)]
  simp only [Int.toNat_of_nonneg ha]

theorem recipe_compiled (A : K) (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0)
    (n : AffineIndex r) (L : ℕ) (p : List (AffineIndex r)) (ρ x : Index r)
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (hp : ∀ m, 0 ≤ (p.getD m (constant 0)).eval (AffineIndex.residuePoint 2 ρ x))
    (hadm : AP (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat L (evaluatedPath p ρ x)) :
    compiled (A^2) (recipe n L p ρ) x =
      metric A (n.eval (AffineIndex.residuePoint 2 ρ x)).toNat L (evaluatedPath p ρ x) := by
  simp only [recipe, product_compiled, List.map_map, metric]
  congr 1
  apply List.map_congr_left
  intro m hm
  have h := (Engine.adm_iff _ _ _).mpr (hadm.2.2.1 m (List.mem_range.mp hm))
  simp only [evaluatedPath_lab] at h ⊢
  dsimp only [Function.comp_apply]
  rw [compiled_mul, theta_compiled_actual A _ n _ ρ x (hp m) hn (hp (m+1)) h,
    loopInv_compiled_actual A hq _ ρ x (hp (m+1)), div_eq_mul_inv]

#print axioms recipe_compiled
end
end JonesRec.Holonomic.MetricRecipe
