import JonesRec.Skein.LoopRacah

/-! Exact scalar balances required by the local quantum half-twist relation.
These are proved from the published q-Racah coefficients, not supplied as
polynomial identities for candidate loop operators. -/
namespace JonesRec.Skein
open JonesRec.QSeries
variable {K : Type*} [Field K]

/-- The interior Racah diagonal satisfies the local half-twist balance.
All denominator guards are explicit; no characteristic-zero assumption. -/
theorem racBe_halfTwist_balance (v N U : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hU : U ≠ 0)
    (hD : (U + U⁻¹) * (v * U + (v * U)⁻¹) ≠ 0) :
    (1 + v⁻¹ * racX v U + v⁻¹ ^ 2) * racBe v N N U =
      2 * v⁻¹ * (v * N + (v * N)⁻¹) ^ 2 := by
  have hc : 1 + v⁻¹ * racX v U + v⁻¹ ^ 2 =
      v⁻¹ * ((U + U⁻¹) * (v * U + (v * U)⁻¹)) := by
    unfold racX
    field_simp
    ring
  rw [hc]
  unfold racBe
  rw [div_self hN]
  rw [mul_assoc, mul_div_cancel₀ _ hD] <;> ring

/-- The vacuum diagonal uses the nonsingular endpoint coefficient. -/
theorem racBe0_halfTwist_balance (v N : K) (hv : v ≠ 0)
    (hD : v + v⁻¹ ≠ 0) :
    (1 + v⁻¹ * racX v 1 + v⁻¹ ^ 2) * racBe0 v N =
      2 * v⁻¹ * (v * N + (v * N)⁻¹) ^ 2 := by
  have hc : 1 + v⁻¹ * racX v 1 + v⁻¹ ^ 2 = 2 * v⁻¹ * (v + v⁻¹) := by
    unfold racX
    simp only [one_pow, mul_one]
    field_simp
    ring
  rw [hc]
  unfold racBe0
  rw [mul_assoc, mul_div_cancel₀ _ hD] <;> ring

#print axioms racBe_halfTwist_balance
#print axioms racBe0_halfTwist_balance
end JonesRec.Skein
