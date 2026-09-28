import JonesRec.TL.Theta
import JonesRec.TL.Tensor

/-!
# The theta net in the tensor model

The corollary of `theta_eq` for the tensor model `Tensor.tensorCat A hA` of `Tensor.lean`, whose loop value is
`-(A² + A⁻²)` (`tensorCat_δ`): the theta net of the tensor model is the engine's `Engine.theta`. This is the only
file of the theta chain that imports `Tensor`; the hypotheses are those of `theta_eq` with `T.δ` replaced by its
value.
-/

namespace JonesRec
namespace TLC

variable {K : Type*} [Field K]

/-- **The theta net of the tensor model is the engine's.** -/
theorem theta_tensor (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ0 : -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) ≠ 0) (m n p : ℕ)
    (hΔ : ∀ k, k < max (m + p) (max (m + n) (n + p)) → JW.Δ (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) k ≠ 0) :
    (Tensor.tensorCat A hA).theta m n p = Engine.theta A (m + p) (m + n) (n + p) :=
  (Tensor.tensorCat A hA).theta_eq A hA h4 (Tensor.tensorCat_δ A hA) (by rw [Tensor.tensorCat_δ]; exact hδ0) m n p
    (by rw [Tensor.tensorCat_δ]; exact hΔ)

end TLC
end JonesRec

-- No `sorry`: prints only Lean's three standard axioms.
#print axioms JonesRec.TLC.theta_tensor
