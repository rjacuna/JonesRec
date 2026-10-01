import JonesRec.Holonomic.TowerBudgetWindow

/-! Canonical finite coefficient budgets for a concrete reconstructed operator.
These maxima inspect only its actual coefficient array; no annihilator search
or residual recurrence is needed to determine the candidate's contribution. -/
namespace JonesRec.Holonomic.PolynomialOreAction
open Polynomial SkewPolynomial JonesRec.Ore
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

def candidateQDegree (c : Fin d → (RatFunc K)[X]) : ℕ :=
  Finset.univ.sup (fun i => (c i).natDegree)

def candidateHeight (c : Fin d → (RatFunc K)[X]) : ℕ :=
  Finset.univ.sup (fun i : Fin d => (Finset.range (candidateQDegree c+1)).sup
    (fun k => RatFuncHeight.intrinsic ((c i).coeff k)))

theorem candidateQDegree_bound (c : Fin d → (RatFunc K)[X]) (i : Fin d) :
    (c i).natDegree ≤ candidateQDegree c :=
  Finset.le_sup (f:=fun i => (c i).natDegree) (Finset.mem_univ i)

theorem candidateHeight_bound (c : Fin d → (RatFunc K)[X]) (i : Fin d) (k : ℕ) :
    RatFuncHeight.Bounded ((c i).coeff k) (candidateHeight c) := by
  classical
  by_cases hk : k < candidateQDegree c+1
  · apply RatFuncHeight.mono (RatFuncHeight.bounded_intrinsic _)
    exact le_trans (Finset.le_sup (f:=fun k => RatFuncHeight.intrinsic ((c i).coeff k))
      (Finset.mem_range.mpr hk))
      (Finset.le_sup (f:=fun i : Fin d => (Finset.range (candidateQDegree c+1)).sup
        (fun k => RatFuncHeight.intrinsic ((c i).coeff k))) (Finset.mem_univ i))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (candidateQDegree_bound c i) (by omega))]
    exact RatFuncHeight.mono RatFuncHeight.zero (Nat.zero_le _)
end
end JonesRec.Holonomic.PolynomialOreAction

namespace JonesRec.Holonomic.RatFuncRecurrenceWindow
open Polynomial PolynomialOreAction JonesRec.Ore
noncomputable section

def candidateCutoff (b : RecurrenceBudget) {d : ℕ} (c : Fin d → F[X]) : ℕ :=
  budgetCutoff (b.applyOperator 4 d (candidateQDegree c) (candidateHeight c))

/-- A finite verification number from the source budget and the actual guessed
coefficient array. The operator, its degree/height bounds, and a residual
recurrence are not additional hypotheses. -/
theorem candidate_annihilates_iff_windows (f : ℕ → F) (b : RecurrenceBudget)
    (hsource : TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0)
      (algebraMap ℚ[X] F) q q_ne_zero f b)
    {d : ℕ} (c : Fin d → F[X]) :
    (∀ n, act q q_ne_zero (ofCoefficients q c) f n = 0) ↔
      ∀ n < candidateCutoff b c, act q q_ne_zero (ofCoefficients q c) f n = 0 := by
  apply guessed_operator_iff_tower_budget_windows f b hsource (ofCoefficients q c)
    d (candidateQDegree c) (candidateHeight c)
  · intro j hj
    exact ofCoefficients_ordLT q c j (by omega)
  · exact ofCoefficients_CoeffQBound q c (candidateQDegree_bound c)
  · exact ofCoefficients_coefficient_height c _ (candidateHeight_bound c)
end
end JonesRec.Holonomic.RatFuncRecurrenceWindow
#print axioms JonesRec.Holonomic.RatFuncRecurrenceWindow.candidate_annihilates_iff_windows
