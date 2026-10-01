import JonesRec.Holonomic.LatticeBoundaryClosure

/-! All-index closure under the polynomial Q-weights appearing in boundary
relations. Recurrence for each boundary is supplied by dimension induction;
no recurrence of the target source is assumed. -/
namespace JonesRec.Holonomic.PolynomialOreAction
open Polynomial
variable {K : Type*} [Field K]
noncomputable section

theorem hasRecurrence_geometric_mul (q : K) (hq : q ≠ 0)
    (a : K) (ha : a ≠ 0) (f : ℕ → K) (hf : HasRecurrence q hq f) :
    HasRecurrence q hq (fun n => a^n*f n) := by
  obtain ⟨d,c,hc,hr⟩ := coefficients_of_hasRecurrence q hq f hf
  apply hasRecurrence_of_coefficients q hq (fun i => C ((a^i.val)⁻¹) * c i)
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i,mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (pow_ne_zero i.val ha))) hi⟩
  · intro n
    have he : ∀ i : Fin d, (a^i.val)⁻¹ * a^(n+i.val) = a^n := by
      intro i
      rw [pow_add]
      calc
        _ = a^n * ((a^i.val)⁻¹ * a^i.val) := by ring
        _ = a^n := by rw [inv_mul_cancel₀ (pow_ne_zero i.val ha),mul_one]
    have hs : (∑ i, (C ((a^i.val)⁻¹) * c i).eval (q^n) * (a^(n+i.val)*f (n+i.val))) =
        a^n * ∑ i, (c i).eval (q^n)*f (n+i.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_mul,eval_C]
      calc
        _ = ((a^i.val)⁻¹ * a^(n+i.val)) * (c i).eval (q^n)*f (n+i.val) := by ring
        _ = _ := by rw [he]; ring
    rw [hs,hr,mul_zero]

theorem hasRecurrence_polynomial_mul (q : K) (hq : q ≠ 0)
    (p : K[X]) (f : ℕ → K) (hf : HasRecurrence q hq f) :
    HasRecurrence q hq (fun n => p.eval (q^n)*f n) := by
  classical
  let g : ℕ → ℕ → K := fun i n => p.coeff i * ((q^i)^n*f n)
  have hg : ∀ i ∈ p.support, HasRecurrence q hq (g i) := by
    intro i _
    exact hasRecurrence_const_mul q hq (p.coeff i) _
      (hasRecurrence_geometric_mul q hq (q^i) (pow_ne_zero i hq) f hf)
  have hs := hasRecurrence_sum q hq p.support g hg
  have he : (∑ i ∈ p.support, g i) = (fun n => p.eval (q^n)*f n) := by
    funext n
    simp only [Finset.sum_apply,g,eval_eq_sum,Polynomial.sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul,← pow_mul, Nat.mul_comm i n]
    ring
  rwa [he] at hs

end
end JonesRec.Holonomic.PolynomialOreAction

#print axioms JonesRec.Holonomic.PolynomialOreAction.hasRecurrence_polynomial_mul
