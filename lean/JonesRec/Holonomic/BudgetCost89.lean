import JonesRec.Holonomic.SourceBudgetCost
import JonesRec.Holonomic.HabiroBudget89

/-! Kernel-checked numeric cost floors for the dimensions of the 8_9 sources.
These are NOT sufficient verification cutoffs. Keeping P a parameter avoids
unfolding the enormous closed budget during definitional equality checking.
JonesBudget89.internal_coordinate_count and HabiroBudget89.internal_coordinate_count
discharge the two dimension premises for the stored presentation. -/
namespace JonesRec.Holonomic.BudgetCost89
open PolynomialOreAction
noncomputable section

lemma jones_order_floor (P : Engine.Plat)
    (hc : PlatGlobalSource.coordinateCount P = 41) :
    696341272098026404630757376 ≤ (JonesQuantitativeBudget.sourceBudget P).order := by
  have hn : 4*4*4^(PlatGlobalSource.coordinateCount P)*(8+1) =
      696341272098026404630757376 := by rw [hc]; decide +kernel
  exact (Nat.le_of_eq hn.symm).trans (JonesQuantitativeBudget.source_order_floor P)

lemma habiro_order_floor (P : Engine.Plat)
    (hc : CyclotomicSourceRecipe.dimension P = 42) :
    2785365088392105618523029504 ≤ (CyclotomicQuantitativeBudget.sourceBudget P).order := by
  have hn : 4*4*4^(CyclotomicSourceRecipe.dimension P)*(8+1) =
      2785365088392105618523029504 := by rw [hc]; decide +kernel
  exact (Nat.le_of_eq hn.symm).trans (CyclotomicQuantitativeBudget.source_order_floor P)

lemma order_le_cutoff (b : RecurrenceBudget) :
    b.order ≤ RatFuncRecurrenceWindow.budgetCutoff b := by
  unfold RatFuncRecurrenceWindow.budgetCutoff RatFuncRecurrenceWindow.cutoff
  omega

lemma ahat_cutoff_floor (P : Engine.Plat)
    (hc : PlatGlobalSource.coordinateCount P = 41) :
    696341272098026404630757376 ≤ RatFuncRecurrenceWindow.budgetCutoff
      ((JonesQuantitativeBudget.sourceBudget P).applyOperator 4 13 130 1960) :=
  (jones_order_floor P hc).trans
    (order_le_cutoff ((JonesQuantitativeBudget.sourceBudget P).applyOperator 4 13 130 1960))

lemma hhat_cutoff_floor (P : Engine.Plat)
    (hc : CyclotomicSourceRecipe.dimension P = 42) :
    2785365088392105618523029504 ≤ RatFuncRecurrenceWindow.budgetCutoff
      ((CyclotomicQuantitativeBudget.sourceBudget P).applyOperator 4 11 22 4752) :=
  (habiro_order_floor P hc).trans
    (order_le_cutoff ((CyclotomicQuantitativeBudget.sourceBudget P).applyOperator 4 11 22 4752))

end
end JonesRec.Holonomic.BudgetCost89
#print axioms JonesRec.Holonomic.BudgetCost89.ahat_cutoff_floor
#print axioms JonesRec.Holonomic.BudgetCost89.hhat_cutoff_floor
