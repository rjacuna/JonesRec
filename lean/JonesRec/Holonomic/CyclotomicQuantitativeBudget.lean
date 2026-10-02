import JonesRec.Holonomic.MixedRecipeBudget
import JonesRec.Holonomic.SourceBudgetCost
import JonesRec.Holonomic.CyclotomicHolonomicity
import JonesRec.Holonomic.GuessedOperatorBudget
import JonesRec.Holonomic.JonesQuantitativeBudget

/-! Source-derived quantitative budgets for the actual Habiro sequence of any
plat knot. Candidate coefficients and sample values do not enter sourceBudget.
The inverse transform is part of the constructive source. -/
namespace JonesRec.Holonomic.CyclotomicQuantitativeBudget
open Polynomial PolynomialOreAction CyclotomicHolonomicity
noncomputable section
set_option maxHeartbeats 1500000

def sourceBudget (P : Engine.Plat) : RecurrenceBudget :=
  MixedRecipe.residueBudget (K:=ℚ) (t:=0) 4 8 4 ((RatFunc.X : RatFunc ℚ)^2)
    (family P)

theorem habiro_hasBudget (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) :
    TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0) (algebraMap ℚ[X] (RatFunc ℚ))
      RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P) (sourceBudget P) := by
  classical
  have hheight : TowerBaseHeight.Bounded 0 (TowerBaseHeight.embedding (K:=ℚ) 0)
      RatFuncRecurrenceWindow.q 4 :=
    (TowerBaseHeight.rank_zero_iff _ _).mpr RatFuncRecurrenceWindow.q_height
  exact MixedRecipe.hasBudget_of_residue_recipes (K:=ℚ) (t:=0)
    (r:=CyclotomicSourceRecipe.dimension P) (B:=4)
    ((RatFunc.X : RatFunc ℚ)^2) RatFuncRecurrenceWindow.q
    (pow_ne_zero 2 RatFunc.X_ne_zero) RatFuncRecurrenceWindow.q_ne_zero hheight
    PlatSymbolic.factorial_parameter_unit_ne_zero PlatSymbolic.factorial_qn_int_ne_zero
    8 4 (by decide) (by decide) (JonesHolonomicity.base_identity _)
    (family P) (family_bases_nonzero P) (family_finiteSupport P)
    (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P) (family_sum P hP)

/-- Cost floor of this conservative residue assembly, not a sufficient cutoff. -/
theorem source_order_floor (P : Engine.Plat) :
    4*4*4^(CyclotomicSourceRecipe.dimension P)*(8+1) ≤ (sourceBudget P).order := by
  exact SourceBudgetCost.residue_order_floor (K:=ℚ) (t:=0)
    (r:=CyclotomicSourceRecipe.dimension P) 4 8 4 (by decide) ((RatFunc.X : RatFunc ℚ)^2)
    (family P)

def candidateCutoff (P : Engine.Plat) {d : ℕ} (c : Fin d → (RatFunc ℚ)[X]) : ℕ :=
  RatFuncRecurrenceWindow.candidateCutoff (sourceBudget P) c

theorem candidate_annihilates_iff_windows (P : Engine.Plat)
    (hP : Engine.Plat.IsPlatKnot P) {d : ℕ} (c : Fin d → (RatFunc ℚ)[X]) :
    (∀ n, act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (ofCoefficients RatFuncRecurrenceWindow.q c)
      (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P) n = 0) ↔
    ∀ n < candidateCutoff P c,
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
        (ofCoefficients RatFuncRecurrenceWindow.q c)
        (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P) n = 0 :=
  RatFuncRecurrenceWindow.candidate_annihilates_iff_windows
    (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) P)
    (sourceBudget P) (habiro_hasBudget P hP) c

end
end JonesRec.Holonomic.CyclotomicQuantitativeBudget
#print axioms JonesRec.Holonomic.CyclotomicQuantitativeBudget.habiro_hasBudget
#print axioms JonesRec.Holonomic.CyclotomicQuantitativeBudget.candidate_annihilates_iff_windows
