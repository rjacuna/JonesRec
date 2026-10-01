import JonesRec.Holonomic.FiniteRecurrenceBudget
import JonesRec.Holonomic.RatFuncHeightNormalization

namespace JonesRec.Holonomic.PolynomialOreAction
open Polynomial SkewPolynomial JonesRec.Ore
variable {K : Type*} [Field K] {q : K}
noncomputable section

theorem eq_ofCoefficients_of_ordLT (P : Op q) (d : ℕ) (hP : OrdLT P d) :
    P = ofCoefficients q (fun i : Fin d => (QPolynomial.ofPoly q).symm (P.coeff i.val)) := by
  apply SkewPolynomial.ext_iff.mpr
  intro j
  by_cases hj : j < d
  · have hh := coefficient_sum_fin_monomial d
      (fun i : Fin d => QPolynomial.ofPoly q ((QPolynomial.ofPoly q).symm (P.coeff i.val))) ⟨j,hj⟩
    simpa only [ofCoefficients,RingEquiv.apply_symm_apply] using hh.symm
  · rw [hP _ (by omega),ofCoefficients_ordLT q _ j (by omega)]

theorem act_sum_apply {ι : Type*} (hq : q ≠ 0) (I : Finset ι) (P : ι → Op q)
    (f : ℕ → K) (n : ℕ) : act q hq (∑ i ∈ I, P i) f n = ∑ i ∈ I, act q hq (P i) f n := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,map_add]
    change act q hq (P i) f n + act q hq (∑ j ∈ I, P j) f n = _
    rw [ih]

theorem act_eq_sum_of_ordLT (hq : q ≠ 0) (P : Op q) (d : ℕ) (hP : OrdLT P d)
    (f : ℕ → K) (n : ℕ) :
    act q hq P f n = ∑ i ∈ Finset.range d,
      (((QPolynomial.ofPoly q).symm (P.coeff i)).eval (q^n))*f (n+i) := by
  conv_lhs => rw [eq_ofCoefficients_of_ordLT P d hP]
  rw [ofCoefficients,act_sum_apply]
  simp only [act_monomial,QPolynomial.eval_ofPoly]
  exact Fin.sum_univ_eq_sum_range (fun i =>
    (((QPolynomial.ofPoly q).symm (P.coeff i)).eval (q^n))*f (n+i)) d

end
end JonesRec.Holonomic.PolynomialOreAction

namespace JonesRec.Holonomic.RatFuncRecurrenceWindow
open Polynomial PolynomialOreAction JonesRec.Ore
noncomputable section

def budgetCutoff (b : RecurrenceBudget) : ℕ := cutoff b.onset b.height b.height b.order

theorem bounds_of_budget {f : ℕ → F} {b : RecurrenceBudget}
    (h : HasRecurrenceBudget q q_ne_zero f b) :
    HasRecurrenceBounds f b.onset b.height b.height b.order := by
  obtain ⟨P,hPn,hPo,hPD,hPH,hPf⟩ := h
  obtain ⟨r,hr⟩ := exists_exactOrd hPn
  have hrb : r ≤ b.order := by
    by_contra hh
    exact hr.2 (hPo r (by omega))
  refine ⟨r,hrb,fun i => (QPolynomial.ofPoly q).symm (P.coeff i),?_,?_,?_⟩
  · exact (QPolynomial.ofPoly q).symm.map_ne_zero_iff.mpr hr.2
  · exact coeffBounds_of_height _ _ (fun j _ => hPH r j)
  · intro n hn
    rw [←act_eq_sum_of_ordLT q_ne_zero P (r+1) hr.1 f n]
    exact hPf n hn

theorem zero_iff_budget_windows {f : ℕ → F} {b : RecurrenceBudget}
    (h : HasRecurrenceBudget q q_ne_zero f b) :
    (∀ n, f n = 0) ↔ ∀ n < budgetCutoff b, f n = 0 :=
  zero_iff_windows (bounds_of_budget h)

theorem q_height : RatFuncHeight.Bounded q 4 := by
  have hx : RatFuncHeight.Bounded (RatFunc.X : F) 1 := by
    simpa using RatFuncHeight.polynomial (Polynomial.X : ℚ[X])
  have hi := RatFuncHeight.inv (RatFuncHeight.pow_bound hx 4)
  simpa only [q,show (-4 : ℤ) = -(4 : ℕ) from rfl,zpow_neg,zpow_natCast] using hi

/-- Executable finite cutoff for any candidate operator with numerical bounds,
from a quantified source presentation. No residual recurrence is an input. -/
theorem guessed_operator_iff_budget_windows
    (f : ℕ → F) (b : RecurrenceBudget) (hsource : HasRecurrenceBudget q q_ne_zero f b)
    (G : Op (K:=F) q) (gOrder gDegree gHeight : ℕ)
    (hGo : OrdLT G (gOrder+1)) (hGD : CoeffQBound G gDegree)
    (hGH : ∀ j k, RatFuncHeight.Bounded
      (((QPolynomial.ofPoly q).symm (G.coeff j)).coeff k) gHeight) :
    (∀ n, act q q_ne_zero G f n = 0) ↔
      ∀ n < budgetCutoff (b.applyOperator 4 gOrder gDegree gHeight),
        act q q_ne_zero G f n = 0 := by
  by_cases hG : G = 0
  · subst G
    simp
  · exact zero_iff_budget_windows (hsource.apply_operator q_ne_zero q_height G gOrder gDegree gHeight hG hGo hGD hGH)
end
end JonesRec.Holonomic.RatFuncRecurrenceWindow
#print axioms JonesRec.Holonomic.RatFuncRecurrenceWindow.guessed_operator_iff_budget_windows
