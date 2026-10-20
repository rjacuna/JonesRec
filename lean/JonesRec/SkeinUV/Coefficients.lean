import JonesRec.QuantumInteger
import JonesRec.SkeinUV.Labels

/-! The generic quantum-integer quotient specializes to the existing balanced
Laurent-polynomial quantum integer. The denominator hypothesis is explicit:
this quotient statement does not cover exceptional specializations. -/
namespace JonesRec.SkeinUV
variable {K : Type*} [Field K]

noncomputable def balanced (A : Kˣ) (n : ℕ) : K :=
  LaurentPolynomial.eval₂ (Int.castRingHom K) A (JonesRec.qint n)

noncomputable def genericQi (A u v : Kˣ) (l : Label) : K :=
  (((Label.power A u v (l.add l) : Kˣ) : K) -
    (((Label.power A u v (l.add l) : Kˣ) : K))⁻¹) /
    ((A : K)^2 - (A : K)^(-2 : ℤ))

theorem balanced_mul (A : Kˣ) (n : ℕ) :
    ((A : K)^2 - (A : K)^(-2 : ℤ)) * balanced A n =
      (A : K)^(2 * (n : ℤ)) - (A : K)^(-(2 * (n : ℤ))) := by
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom K) A)
    (JonesRec.qint_mul_eq n)
  simpa [balanced, JonesRec.mono, LaurentPolynomial.eval₂_T, zpow_ofNat] using h

/-- All accepted integer-color specializations, rather than finite tests. -/
theorem genericQi_specialize (A : Kˣ) (l : Label) (a b : ℤ) (n : ℕ)
    (hcolor : l.evaluate a b = (n : ℤ))
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0) :
    genericQi A (A^a) (A^b) l = balanced A n := by
  unfold genericQi
  rw [Label.power_specialize, Label.evaluate_add, hcolor]
  apply (div_eq_iff hden).mpr
  have h := balanced_mul A n
  simpa only [two_mul, Units.val_zpow_eq_zpow_val, zpow_neg] using h.symm.trans
    (mul_comm _ _)

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.balanced_mul
#print axioms JonesRec.SkeinUV.genericQi_specialize
