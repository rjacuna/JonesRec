import JonesRec.Character.RileyChecks

namespace JonesRec.Character.Riley

open Polynomial

/-- A scaled Bezout identity is a separability certificate over a field. -/
theorem separable_of_scaled_bezout {K : Type*} [Field K] (f a b : K[X]) (c : K)
    (hc : c ≠ 0) (h : a * f + b * derivative f = C c) : f.Separable := by
  refine ⟨C c⁻¹ * a, C c⁻¹ * b, ?_⟩
  calc
    C c⁻¹ * a * f + C c⁻¹ * b * derivative f = C c⁻¹ * (a * f + b * derivative f) := by ring
    _ = 1 := by rw [h, ← C_mul, inv_mul_cancel₀ hc, C_1]

end JonesRec.Character.Riley
