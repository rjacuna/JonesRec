import JonesRec.Skein.K811RaisingReadoutAll
import JonesRec.Skein.PeripheralColorConvention

/-! Actual formal-color guards for the factored raw peripheral target.
No exterior relation or operator membership is assumed. -/
namespace JonesRec.Skein
open JonesRec.TLC

noncomputable def peripheralZ (c j : ℕ) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ)^((2*(c+j+1) : ℕ) : ℤ) -
    (RatFunc.X : RatFunc ℚ)^(-((2*(c+j+1) : ℕ) : ℤ))

noncomputable def peripheralRawClearing (r c : ℕ) : RatFunc ℚ :=
  ((RatFunc.X : RatFunc ℚ)^(2 : ℤ)-(RatFunc.X : RatFunc ℚ)^(-2 : ℤ))^r *
    ∏ j ∈ Finset.range (r+1), peripheralZ c j

/-- Every actual shifted color is positive, including c=j=0. -/
theorem peripheralZ_ne_zero (c j : ℕ) : peripheralZ c j ≠ 0 := by
  have hq := Recon.Specialise.qint_X_ne (K := ℚ) (c+j+1) (by omega)
  change (peripheralZ c j / ((RatFunc.X : RatFunc ℚ)^(2 : ℤ)-
    (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) ≠ 0 at hq
  exact (div_ne_zero_iff.mp hq).1

/-- Denominator clearing loses no all-Nat information, at any order. -/
theorem peripheralRawClearing_ne_zero (r c : ℕ) : peripheralRawClearing r c ≠ 0 := by
  unfold peripheralRawClearing
  apply mul_ne_zero
  · apply pow_ne_zero
    exact h4_of_qint (RatFunc.X : RatFunc ℚ)
      (Recon.Specialise.qint_X_ne (K := ℚ) 1 (by omega))
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ => peripheralZ_ne_zero c j)

/-- In particular the unchanged raw order-thirteen target has no exceptional
natural-index denominator. This does not assert its value is zero. -/
theorem peripheralRaw13Clearing_zero_iff (c : ℕ) (x : RatFunc ℚ) :
    peripheralRawClearing 13 c * x = 0 ↔ x = 0 := by
  exact mul_eq_zero.trans (or_iff_right (peripheralRawClearing_ne_zero 13 c))

#print axioms peripheralZ_ne_zero
#print axioms peripheralRawClearing_ne_zero
#print axioms peripheralRaw13Clearing_zero_iff
end JonesRec.Skein
