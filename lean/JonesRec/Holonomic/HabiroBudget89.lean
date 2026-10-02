import JonesRec.Holonomic.JonesBudget89
import JonesRec.Holonomic.CyclotomicQuantitativeBudget

/-! Concrete source-derived Habiro cutoff for the stored 8_9 Hhat. The
numerical coefficient bounds below are measured inputs; their obligations
must still be proved for the actual coefficient array. -/
namespace JonesRec.Holonomic.HabiroBudget89
open Polynomial PolynomialOreAction JonesRec.Ore
noncomputable section

abbrev presentation : Engine.Plat := JonesBudget89.presentation

theorem presentation_is_knot : Engine.Plat.IsPlatKnot presentation := by decide +kernel

theorem internal_coordinate_count : CyclotomicSourceRecipe.dimension presentation = 42 := by decide +kernel

def sourceBudget : RecurrenceBudget := CyclotomicQuantitativeBudget.sourceBudget presentation

theorem habiro_hasBudget :
    TowerOre.HasRecurrenceBudget (K:=ℚ) (r:=0) (algebraMap ℚ[X] (RatFunc ℚ))
      RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero
      (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) sourceBudget :=
  CyclotomicQuantitativeBudget.habiro_hasBudget presentation presentation_is_knot

/-- A scalar cutoff expression using the measured bounds of the stored Hhat
on the Habiro index k, where F(k)=C(k). Height is in A, with q=A^-4. -/
def storedHhatCutoff : ℕ :=
  RatFuncRecurrenceWindow.budgetCutoff (sourceBudget.applyOperator 4 11 22 5312)

def normalizedHhatCutoff : ℕ :=
  RatFuncRecurrenceWindow.budgetCutoff (sourceBudget.applyOperator 4 11 22 4752)

def normalizedHhat (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q) :=
  SkewPolynomial.monomial 0 (QPolynomial.ofPoly RatFuncRecurrenceWindow.q
    (Polynomial.C (RatFuncRecurrenceWindow.q^(-664 : ℤ)))) * G

theorem normalized_action (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (f : ℕ → RatFunc ℚ) (n : ℕ) :
    act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero (normalizedHhat G) f n =
      RatFuncRecurrenceWindow.q^(-664 : ℤ) *
        act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G f n := by
  rw [normalizedHhat,PolynomialOreAction.act_mul,PolynomialOreAction.act_monomial,
    QPolynomial.eval_ofPoly,Polynomial.eval_C,Nat.add_zero]

theorem normalized_action_zero_iff (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (f : ℕ → RatFunc ℚ) (n : ℕ) :
    act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero (normalizedHhat G) f n = 0 ↔
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G f n = 0 := by
  rw [normalized_action,mul_eq_zero]
  simp [zpow_ne_zero _ RatFuncRecurrenceWindow.q_ne_zero]

/-- Membership of any operator with these bounds is decided by this finite
prefix. The coefficient bounds must be checked against the actual candidate;
the extraction report alone is not their Lean proof. -/
theorem hhat_annihilates_iff_windows
    (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (horder : OrdLT G 12) (hdegree : CoeffQBound G 22)
    (hheight : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly RatFuncRecurrenceWindow.q).symm (G.coeff j)).coeff k) 5312) :
    (∀ n, act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
      (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) n = 0) ↔
    ∀ n < storedHhatCutoff,
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
        (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) n = 0 :=
  RatFuncRecurrenceWindow.guessed_operator_iff_tower_budget_windows
    (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) sourceBudget habiro_hasBudget G 11 22 5312
    horder hdegree hheight

theorem normalized_hhat_annihilates_iff_windows
    (G : Op (K:=RatFunc ℚ) RatFuncRecurrenceWindow.q)
    (horder : OrdLT (normalizedHhat G) 12)
    (hdegree : CoeffQBound (normalizedHhat G) 22)
    (hheight : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly RatFuncRecurrenceWindow.q).symm
        ((normalizedHhat G).coeff j)).coeff k) 4752) :
    (∀ n, act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
      (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) n = 0) ↔
    ∀ n < normalizedHhatCutoff,
      act RatFuncRecurrenceWindow.q RatFuncRecurrenceWindow.q_ne_zero G
        (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) n = 0 := by
  have h := RatFuncRecurrenceWindow.guessed_operator_iff_tower_budget_windows
    (Ore.HabiroSource.habiroFromPlat (RatFunc.X : RatFunc ℚ) presentation) sourceBudget habiro_hasBudget
    (normalizedHhat G) 11 22 4752 horder hdegree hheight
  simpa only [normalized_action_zero_iff,normalizedHhatCutoff] using h

end
end JonesRec.Holonomic.HabiroBudget89
#print axioms JonesRec.Holonomic.HabiroBudget89.habiro_hasBudget
#print axioms JonesRec.Holonomic.HabiroBudget89.hhat_annihilates_iff_windows
#print axioms JonesRec.Holonomic.HabiroBudget89.normalized_hhat_annihilates_iff_windows
