import JonesRec.Holonomic.CyclotomicSource

/-! Final constructive C-source interface. The input is a proved mixed-recipe
presentation of the full Jones source, rather than a Jones recurrence.
The inverse recipe, support, and exact C finite-sum identity are discharged
here. This interface does not assert that the full Jones recipe exists yet. -/
namespace JonesRec.Holonomic.CyclotomicRecipe
open JonesRec.Ore JonesRec.Holonomic.HabiroKernelSupport
noncomputable section
variable {r : ℕ}

/-- Assemble C from a supplied actual J-source recipe. Coordinates may be
embedded in any fixed integer lattice; only their affine selectors matter. -/
theorem exists_source_recipe (P : Engine.Plat)
    (D : MixedRecipe.Data (RatFunc ℚ) r) (hD : ∀ i, D.bases i ≠ 0)
    (outer inner : AffineIndex r)
    (embed : ℕ → CyclotomicSource.Coordinates P → Index r)
    (houter : ∀ k z, outer.eval (embed k z) = (k : ℤ))
    (hinner : ∀ k z, inner.eval (embed k z) = z.1)
    (hJ : ∀ k z, 0 ≤ z.1 → MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) D (embed k z) =
      PlatGlobalSource.jonesSource (RatFunc.X : RatFunc ℚ) P z.1.toNat z.2) :
    ∃ C : MixedRecipe.Data (RatFunc ℚ) r,
      (∀ i, C.bases i ≠ 0) ∧
      (∀ k z, MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) C (embed k z) =
        CyclotomicSource.positiveCompiledKnotSource P k z) ∧
      (∀ k, Function.HasFiniteSupport
        (fun z => MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) C (embed k z))) := by
  letI := CyclotomicSource.symbolic_fourth_generic
  let C := HabiroInverseRecipe.inverseProduct ((RatFunc.X : RatFunc ℚ)^2) D ![outer,inner]
  have he (k : ℕ) (z : CyclotomicSource.Coordinates P) :
      MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) C (embed k z) =
        CyclotomicSource.positiveCompiledKnotSource P k z := by
    simp only [C, HabiroInverseRecipe.inverseProduct_compiled,
      Matrix.cons_val_zero, Matrix.cons_val_one, houter, hinner,
      CyclotomicSource.positiveCompiledKnotSource, HabiroInverseRecipe.mixedData_compiled_eq]
    by_cases hi : 0 ≤ z.1
    · rw [hJ k z hi]
    · rw [weight_negative_i _ _ _ (by omega)]
      simp
  refine ⟨C, HabiroInverseRecipe.inverseProduct_bases_nonzero _ D hD _, he, ?_⟩
  intro k
  have he' : (fun z => MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) C (embed k z)) =
      CyclotomicSource.knotSource P k := by
    funext z
    rw [he, CyclotomicSource.positiveCompiledKnotSource_eq]
  rw [he']
  exact CyclotomicSource.knotSource_finiteSupport P k

/-- The resulting recipe presents the existing cyclotomic knot sequence at
all indices, once the Jones-source presentation has actually been supplied. -/
theorem exists_habiro_recipe (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P)
    (D : MixedRecipe.Data (RatFunc ℚ) r) (hD : ∀ i, D.bases i ≠ 0)
    (outer inner : AffineIndex r)
    (embed : ℕ → CyclotomicSource.Coordinates P → Index r)
    (houter : ∀ k z, outer.eval (embed k z) = (k : ℤ))
    (hinner : ∀ k z, inner.eval (embed k z) = z.1)
    (hJ : ∀ k z, 0 ≤ z.1 → MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) D (embed k z) =
      PlatGlobalSource.jonesSource (RatFunc.X : RatFunc ℚ) P z.1.toNat z.2) :
    ∃ C : MixedRecipe.Data (RatFunc ℚ) r,
      (∀ i, C.bases i ≠ 0) ∧
      (∀ k, Function.HasFiniteSupport
        (fun z => MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) C (embed k z))) ∧
      ∀ k, HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P k =
        ∑ᶠ z, MixedRecipe.compiled ((RatFunc.X : RatFunc ℚ)^2) C (embed k z) := by
  obtain ⟨C,hC,he,hfinite⟩ := exists_source_recipe P D hD outer inner embed houter hinner hJ
  refine ⟨C,hC,hfinite,fun k => ?_⟩
  rw [CyclotomicSource.habiro_eq_positive_compiled_source P hP]
  exact finsum_congr (fun z => (he k z).symm)

end
end JonesRec.Holonomic.CyclotomicRecipe

#print axioms JonesRec.Holonomic.CyclotomicRecipe.exists_habiro_recipe
