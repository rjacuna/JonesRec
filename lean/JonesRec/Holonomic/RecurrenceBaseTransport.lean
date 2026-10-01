import JonesRec.Holonomic.ResidueRecurrence
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Expand

/-! Change the multiplication parameter without changing the sequence index.
These exact all-index transports connect the factorial base A² to the Jones
convention Q F(n)=A^(-4n) F(n). -/
namespace JonesRec.Holonomic.PolynomialOreAction
open Polynomial
variable {K : Type*} [Field K]
noncomputable section

theorem hasRecurrence_of_basePower (q : K) (hq : q ≠ 0) (M : ℕ) (hM : 0 < M)
    (f : ℕ → K) (hf : HasRecurrence (q^M) (pow_ne_zero _ hq) f) :
    HasRecurrence q hq f := by
  obtain ⟨d,c,hc,hr⟩ := coefficients_of_hasRecurrence (q^M) (pow_ne_zero _ hq) f hf
  apply hasRecurrence_of_coefficients q hq (fun i => expand K M (c i))
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i,(expand_eq_zero hM).not.mpr hi⟩
  · intro n
    simpa only [expand_eval, ← pow_mul, Nat.mul_comm n M] using hr n

/-- Invert the Q parameter by reflecting every coefficient at the same
degree. A common nonzero multiplier is cancelled; no index is exceptional. -/
theorem hasRecurrence_inverse (q : K) (hq : q ≠ 0)
    (f : ℕ → K) (hf : HasRecurrence q hq f) :
    HasRecurrence q⁻¹ (inv_ne_zero hq) f := by
  classical
  obtain ⟨d,c,hc,hr⟩ := coefficients_of_hasRecurrence q hq f hf
  let D : ℕ := Finset.univ.sup (fun i => (c i).natDegree)
  have hD : ∀ i, (c i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ i)
  apply hasRecurrence_of_coefficients q⁻¹ (inv_ne_zero hq) (fun i => (c i).reflect D)
  · obtain ⟨i,hi⟩ := hc
    exact ⟨i,reflect_eq_zero_iff.not.mpr hi⟩
  · intro n
    letI : Invertible (q^n) := invertibleOfNonzero (pow_ne_zero n hq)
    have he : ∀ i, ((c i).reflect D).eval ((q⁻¹)^n) * (q^n)^D =
        (c i).eval (q^n) := by
      intro i
      simpa only [Polynomial.eval₂_id, invOf_eq_inv, inv_pow]
        using eval₂_reflect_mul_pow (RingHom.id K) (q^n) D (c i) (hD i)
    apply mul_right_cancel₀ (pow_ne_zero D (pow_ne_zero n hq))
    rw [zero_mul, Finset.sum_mul]
    have h : (∑ i, ((c i).reflect D).eval ((q⁻¹)^n) * f (n+i.val) * (q^n)^D) =
        ∑ i, (c i).eval (q^n) * f (n+i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_right_comm, he]
    rw [h,hr]

end
end JonesRec.Holonomic.PolynomialOreAction

#print axioms JonesRec.Holonomic.PolynomialOreAction.hasRecurrence_inverse
