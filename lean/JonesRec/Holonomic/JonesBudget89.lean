import JonesRec.Holonomic.JonesQuantitativeBudget

/-! Concrete source input for the stored 8_9 four-plat. This instantiates the
source-derived bound without assuming a reconstructed operator annihilates J.
No numerical evaluation of the enormous source budget is asserted. -/
namespace JonesRec.Holonomic.JonesBudget89
open Polynomial PolynomialOreAction JonesRec.Ore
noncomputable section

def presentation : Engine.Plat :=
  ⟨2,[2,2,2,-1,2,-1,-1,2],[(1,2),(3,4)],[(1,2),(3,4)]⟩

theorem presentation_is_knot : Engine.Plat.IsPlatKnot presentation := by decide +kernel

theorem internal_coordinate_count : PlatGlobalSource.coordinateCount presentation = 41 := by decide +kernel

def sourceBudget : RecurrenceBudget := JonesQuantitativeBudget.sourceBudget presentation

theorem jones_hasBudget :
    TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0) (algebraMap ℚ[X] (RatFunc ℚ))
      RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (PlatSymbolic.jones presentation) sourceBudget :=
  JonesQuantitativeBudget.jones_hasBudget presentation presentation_is_knot

/-- A scalar cutoff expression using the measured bounds of the stored Ahat
on the formal index n, where F(n)=J(n+1). Height is in A, with q=A^-4. -/
def storedAhatCutoff : ℕ :=
  RatFuncRecurrenceWindow.budgetCutoff (sourceBudget.applyOperator 4 13 130 3908)

def normalizedAhatCutoff : ℕ :=
  RatFuncRecurrenceWindow.budgetCutoff (sourceBudget.applyOperator 4 13 130 1960)

def normalizedAhat (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q) :=
  SkewPolynomial.monomial 0 (QPolynomial.ofPoly RatFuncRecurrenceWindow.q
    (Polynomial.C (RatFuncRecurrenceWindow.q^(-487 : ℤ)))) * G

theorem normalized_action (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (f : ℕ → RatFunc ℚ) (n : ℕ) :
    act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero (normalizedAhat G) f n =
      RatFuncRecurrenceWindow.q^(-487 : ℤ) *
        act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G f n := by
  rw [normalizedAhat,PolynomialOreAction.act_mul,PolynomialOreAction.act_monomial,
    QPolynomial.eval_ofPoly,Polynomial.eval_C,Nat.add_zero]

theorem normalized_action_zero_iff (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (f : ℕ → RatFunc ℚ) (n : ℕ) :
    act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero (normalizedAhat G) f n = 0 ↔
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G f n = 0 := by
  rw [normalized_action,mul_eq_zero]
  simp [zpow_ne_zero _ RatFuncRecurrenceWindow.q_ne_zero]

/-- Membership of any operator with these bounds is decided by this finite
prefix. The coefficient bounds must be checked against the actual candidate;
the extraction report alone is not their Lean proof. -/
theorem ahat_annihilates_iff_windows
    (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (horder : OrdLT G 14) (hdegree : CoeffQBound G 130)
    (hheight : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly RatFuncRecurrenceWindow.q).symm (G.coeff j)).coeff k) 3908) :
    (∀ n, act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
      (PlatSymbolic.jones presentation) n = 0) ↔
    ∀ n < storedAhatCutoff,
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
        (PlatSymbolic.jones presentation) n = 0 :=
  RatFuncRecurrenceWindow.guessed_operator_iff_tower_budget_windows
    (PlatSymbolic.jones presentation) sourceBudget jones_hasBudget G 13 130 3908
    horder hdegree hheight

theorem normalized_ahat_annihilates_iff_windows
    (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (horder : OrdLT (normalizedAhat G) 14)
    (hdegree : CoeffQBound (normalizedAhat G) 130)
    (hheight : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly RatFuncRecurrenceWindow.q).symm
        ((normalizedAhat G).coeff j)).coeff k) 1960) :
    (∀ n, act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
      (PlatSymbolic.jones presentation) n = 0) ↔
    ∀ n < normalizedAhatCutoff,
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
        (PlatSymbolic.jones presentation) n = 0 := by
  have h := RatFuncRecurrenceWindow.guessed_operator_iff_tower_budget_windows
    (PlatSymbolic.jones presentation) sourceBudget jones_hasBudget
    (normalizedAhat G) 13 130 1960 horder hdegree hheight
  simpa only [normalized_action_zero_iff,normalizedAhatCutoff] using h

end
end JonesRec.Holonomic.JonesBudget89
#print axioms JonesRec.Holonomic.JonesBudget89.jones_hasBudget
#print axioms JonesRec.Holonomic.JonesBudget89.ahat_annihilates_iff_windows
#print axioms JonesRec.Holonomic.JonesBudget89.normalized_ahat_annihilates_iff_windows
