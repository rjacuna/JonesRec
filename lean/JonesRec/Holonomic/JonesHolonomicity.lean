import JonesRec.Holonomic.JonesSourceSupport
import JonesRec.Holonomic.MixedRecipeRecurrence
import JonesRec.Holonomic.SymbolicFactorialBase

/-! Garoufalidis–Le q-holonomicity for the actual Jones sequence of an
arbitrary plat knot. A constructive mixed source supplies the recurrence;
no guessed or separately supplied Jones recurrence is a premise. -/
namespace JonesRec.Holonomic.JonesHolonomicity
open PolynomialOreAction PlatGlobalSource JonesSourceSupport
noncomputable section
variable {K : Type*} [Field K]

theorem base_identity (A : K) :
    ((A^2)^8)⁻¹ = (A^(-4 : ℤ))^4 := by
  rw [← pow_mul]
  rw [← zpow_natCast (A^(-4 : ℤ)) 4, ← zpow_mul]
  norm_num [zpow_ofNat]


/-- Every actual plat state sum has a nonzero all-index polynomial
recurrence, with Q acting by A^(-4n). Source genericity is explicit here. -/
theorem jonesSum_hasRecurrence [DecidableEq K] (A : K) (hA : A ≠ 0)
    (hunit : A^2-(A^2)⁻¹ ≠ 0)
    (hquantum : ∀ m : ℤ, 0 ≤ m → QSeries.qn (A^2) (m+1) ≠ 0)
    (P : Engine.Plat) :
    HasRecurrence (A^(-4 : ℤ)) (zpow_ne_zero _ hA) (Ore.PlatSource.jonesSum A P) := by
  exact MixedRecipe.hasRecurrence_of_residue_recipes (A^2) (A^(-4 : ℤ))
    (pow_ne_zero 2 hA) (zpow_ne_zero _ hA) hunit hquantum
    8 4 (by decide) (by decide) (base_identity A)
    (fun ρ σ => recipe4 A P (totalResidue P ρ σ))
    (fun ρ σ i => recipe4_bases_nonzero A hA P _ i)
    (fun ρ σ n => compiled4_finiteSupport A hA hquantum P _
      (by simp only [totalResidue,Fin.cons_zero]; omega) n)
    (Ore.PlatSource.jonesSum A P) (jonesSum_eq_residue_multisums A hA hquantum P)

/-- q-holonomicity of the existing formal Jones polynomial sequence for
every plat knot. All symbolic genericity obligations are discharged. -/
theorem jones_hasRecurrence (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) :
    HasRecurrence ((RatFunc.X : RatFunc ℚ)^(-4 : ℤ))
      (zpow_ne_zero _ RatFunc.X_ne_zero) (PlatSymbolic.jones P) := by
  classical
  have h := jonesSum_hasRecurrence (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
    PlatSymbolic.factorial_parameter_unit_ne_zero PlatSymbolic.factorial_qn_int_ne_zero P
  have he : Ore.PlatSource.jonesSum (RatFunc.X : RatFunc ℚ) P = PlatSymbolic.jones P :=
    funext (PlatSymbolic.source_eq P hP)
  rwa [he] at h

end
end JonesRec.Holonomic.JonesHolonomicity

#print axioms JonesRec.Holonomic.JonesHolonomicity.jones_hasRecurrence
