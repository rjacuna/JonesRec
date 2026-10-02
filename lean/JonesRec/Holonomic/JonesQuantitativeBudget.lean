import JonesRec.Holonomic.MixedRecipeBudget
import JonesRec.Holonomic.SourceBudgetCost
import JonesRec.Holonomic.JonesHolonomicity
import JonesRec.Holonomic.GuessedOperatorBudget

/-! A quantitative recurrence budget extracted from the actual plat Jones
presentation. The reconstructed operator and its residual recurrence are not
inputs. Candidate membership follows from the existing finite cutoff theorem. -/
namespace JonesRec.Holonomic.JonesQuantitativeBudget
open Polynomial PolynomialOreAction JonesSourceSupport
noncomputable section
set_option maxHeartbeats 1500000

def sourceBudget (P : Engine.Plat) : RecurrenceBudget :=
  MixedRecipe.residueBudget (K:=ℚ) (t:=0) 4 8 4 ((RatFunc.X : RatFunc ℚ)^2)
    (fun rho sigma => recipe4 (RatFunc.X : RatFunc ℚ) P (totalResidue P rho sigma))

/-- Budget for the actual state sum, with every genericity obligation proved
at the symbolic factorial parameter. No source recurrence is supplied. -/
theorem jonesSum_hasBudget (P : Engine.Plat) :
    TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0) (algebraMap ℚ[X] (RatFunc ℚ))
      RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (Ore.PlatSource.jonesSum (RatFunc.X : RatFunc ℚ) P) (sourceBudget P) := by
  classical
  have hheight : TowerBaseHeight.Bounded 0 (TowerBaseHeight.embedding (K:=ℚ) 0)
      RatFuncRecurrenceWindow.q 4 :=
    (TowerBaseHeight.rank_zero_iff _ _).mpr RatFuncRecurrenceWindow.q_height
  exact MixedRecipe.hasBudget_of_residue_recipes (K:=ℚ) (t:=0)
    (r:=PlatGlobalSource.coordinateCount P) (B:=4)
    ((RatFunc.X : RatFunc ℚ)^2) RatFuncRecurrenceWindow.q
    (pow_ne_zero 2 RatFunc.X_ne_zero) RatFuncRecurrenceWindow.q_ne_zero hheight
    PlatSymbolic.factorial_parameter_unit_ne_zero PlatSymbolic.factorial_qn_int_ne_zero
    8 4 (by decide) (by decide) (JonesHolonomicity.base_identity _)
    (fun rho sigma => recipe4 (RatFunc.X : RatFunc ℚ) P (totalResidue P rho sigma))
    (fun rho sigma i => recipe4_bases_nonzero _ RatFunc.X_ne_zero P _ i)
    (fun rho sigma n => compiled4_finiteSupport _ RatFunc.X_ne_zero
      PlatSymbolic.factorial_qn_int_ne_zero P _
      (by simp only [totalResidue,Fin.cons_zero]; omega) n)
    (Ore.PlatSource.jonesSum (RatFunc.X : RatFunc ℚ) P)
    (jonesSum_eq_residue_multisums _ RatFunc.X_ne_zero
      PlatSymbolic.factorial_qn_int_ne_zero P)

/-- Quantitative source budget for the existing formal Jones sequence of
every plat knot, derived entirely from its presentation. -/
theorem jones_hasBudget (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P) :
    TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0) (algebraMap ℚ[X] (RatFunc ℚ))
      RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (PlatSymbolic.jones P) (sourceBudget P) := by
  have he : Ore.PlatSource.jonesSum (RatFunc.X : RatFunc ℚ) P = PlatSymbolic.jones P :=
    funext (PlatSymbolic.source_eq P hP)
  simpa only [he] using jonesSum_hasBudget P

/-- Cost floor of this conservative residue assembly, not a sufficient cutoff. -/
theorem source_order_floor (P : Engine.Plat) :
    4*4*4^(PlatGlobalSource.coordinateCount P)*(8+1) ≤ (sourceBudget P).order := by
  exact SourceBudgetCost.residue_order_floor (K:=ℚ) (t:=0)
    (r:=PlatGlobalSource.coordinateCount P) 4 8 4 (by decide) ((RatFunc.X : RatFunc ℚ)^2)
    (fun rho sigma => recipe4 (RatFunc.X : RatFunc ℚ) P (totalResidue P rho sigma))

def candidateCutoff (P : Engine.Plat) {d : ℕ} (c : Fin d → (RatFunc ℚ)[X]) : ℕ :=
  RatFuncRecurrenceWindow.candidateCutoff (sourceBudget P) c

/-- All-index membership of any reconstructed coefficient array follows
from finitely many actual Jones residual values. Its source budget is proved
above; neither an input Jones recurrence nor a residual recurrence is a premise. -/
theorem candidate_annihilates_iff_windows (P : Engine.Plat)
    (hP : Engine.Plat.IsPlatKnot P) {d : ℕ} (c : Fin d → (RatFunc ℚ)[X]) :
    (∀ n, act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (ofCoefficients RatFuncRecurrenceWindow.q c) (PlatSymbolic.jones P) n = 0) ↔
    ∀ n < candidateCutoff P c,
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
        (ofCoefficients RatFuncRecurrenceWindow.q c) (PlatSymbolic.jones P) n = 0 :=
  RatFuncRecurrenceWindow.candidate_annihilates_iff_windows
    (PlatSymbolic.jones P) (sourceBudget P) (jones_hasBudget P hP) c

end
end JonesRec.Holonomic.JonesQuantitativeBudget
#print axioms JonesRec.Holonomic.JonesQuantitativeBudget.jones_hasBudget
#print axioms JonesRec.Holonomic.JonesQuantitativeBudget.candidate_annihilates_iff_windows
