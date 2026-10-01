import JonesRec.Holonomic.TowerRecurrenceBudget
import JonesRec.Holonomic.RecurrenceBaseTransport

/-! Reciprocal Q-parameter transport preserves every recurrence budget.
The common polynomial reflection only permutes coefficient values. -/
namespace JonesRec.Holonomic.TowerOre
open Polynomial SkewPolynomial JonesRec.Ore PolynomialOreAction
noncomputable section
variable {K F : Type*} [Field K] [Field F] {r : ℕ}
  {φ : PolyTower.ring K[X] r →+* F} {q : F}

/-- Extract exactly the already bounded finite coefficient family. -/
theorem HasRecurrenceBudget.coefficients (hq : q ≠ 0) {f : ℕ → F}
    {b : RecurrenceBudget} (h : HasRecurrenceBudget φ q hq f b) :
    ∃ c : Fin (b.order+1) → F[X], (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ b.qDegree) ∧
      (∀ i j, TowerBaseHeight.Bounded r φ ((c i).coeff j) b.height) ∧
      ∀ n, b.onset ≤ n → ∑ i, (c i).eval (q^n)*f (n+i.val) = 0 := by
  classical
  obtain ⟨P,hP,hPo,hQ,hH,hr⟩ := h
  let c : Fin (b.order+1) → F[X] := fun i => (QPolynomial.ofPoly q).symm (P.coeff i.val)
  have he : ofCoefficients q c = P := by
    apply SkewPolynomial.ext_iff.mpr
    intro j
    by_cases hj : j < b.order+1
    · have hh := coefficient_sum_fin_monomial (q:=q) (b.order+1)
        (fun i => QPolynomial.ofPoly q (c i)) ⟨j,hj⟩
      simpa only [ofCoefficients,c,RingEquiv.apply_symm_apply] using hh
    · rw [ofCoefficients,coefficient_sum,hPo j (by omega)]
      apply Finset.sum_eq_zero
      intro i _
      rw [SkewPolynomial.coeff_monomial,if_neg (by have := i.isLt; omega)]
  have hc : ∃ i, c i ≠ 0 := by
    by_contra hh
    push Not at hh
    have hz : ofCoefficients q c = 0 := by
      simp [ofCoefficients,hh]
    exact hP (he.symm.trans hz)
  refine ⟨c,hc,fun i => hQ i.val,fun i j => hH i.val j,?_⟩
  intro n hn
  rw [←act_ofCoefficients q hq c f n,he]
  exact hr n hn

/-- Inverting the sequence multiplication parameter leaves onset, order,
Q-degree, and distinguished parameter height unchanged. -/
theorem HasRecurrenceBudget.inverse (hq : q ≠ 0) {f : ℕ → F}
    {b : RecurrenceBudget} (h : HasRecurrenceBudget φ q hq f b) :
    HasRecurrenceBudget φ q⁻¹ (inv_ne_zero hq) f b := by
  classical
  obtain ⟨c,hc,hD,hH,hr⟩ := h.coefficients hq
  let c' := fun i => (c i).reflect b.qDegree
  have hc' : ∃ i, c' i ≠ 0 := by
    obtain ⟨i,hi⟩ := hc
    exact ⟨i,reflect_eq_zero_iff.not.mpr hi⟩
  have hD' : ∀ i, (c' i).natDegree ≤ b.qDegree := by
    intro i
    exact natDegree_reflect_le.trans (max_le le_rfl (hD i))
  have hH' : ∀ i j, TowerBaseHeight.Bounded r φ ((c' i).coeff j) b.height := by
    intro i j
    rw [show (c' i).coeff j = (c i).coeff (revAt b.qDegree j) from coeff_reflect _ _ _]
    exact hH i _
  refine ⟨ofCoefficients q⁻¹ c',ofCoefficients_ne_zero _ c' hc',
    ofCoefficients_ordLT _ c',ofCoefficients_CoeffQBound _ c' hD',
    ofCoefficients_coefficient_height c' _ hH',?_⟩
  intro n hn
  rw [act_ofCoefficients]
  letI : Invertible (q^n) := invertibleOfNonzero (pow_ne_zero n hq)
  have he : ∀ i, (c' i).eval ((q⁻¹)^n)*(q^n)^b.qDegree = (c i).eval (q^n) := by
    intro i
    simpa only [c',Polynomial.eval₂_id,invOf_eq_inv,inv_pow] using
      eval₂_reflect_mul_pow (RingHom.id F) (q^n) b.qDegree (c i) (hD i)
  apply mul_right_cancel₀ (pow_ne_zero b.qDegree (pow_ne_zero n hq))
  rw [zero_mul,Finset.sum_mul]
  calc
    _ = ∑ i, (c i).eval (q^n)*f (n+i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_right_comm,he]
    _ = 0 := hr n hn

end
end JonesRec.Holonomic.TowerOre
#print axioms JonesRec.Holonomic.TowerOre.HasRecurrenceBudget.inverse
