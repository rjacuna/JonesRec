import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A local source quotient identity lifts with its flux to every spectator
state. The spectator matrix in the shifted flux must be the same matrix;
this states explicitly the independence needed in the first summation index. -/
namespace JonesRec.Holonomic.TensorQuotientLift
open scoped Kronecker
variable {K ι κ τ : Type*} [CommRing K]
  [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]

/-- Lift a complete local relation, including its first-index flux. -/
theorem lift (Bnext B Fnext F : Matrix ι κ K)
    (M Mfirst : Matrix κ κ K) (T : Matrix ι ι K)
    (tail : Matrix τ τ K)
    (h : Bnext * M = T * B + (Fnext * Mfirst - F)) :
    (Bnext ⊗ₖ (1 : Matrix τ τ K)) * (M ⊗ₖ tail) =
      (T ⊗ₖ tail) * (B ⊗ₖ (1 : Matrix τ τ K)) +
      ((Fnext ⊗ₖ tail) * (Mfirst ⊗ₖ (1 : Matrix τ τ K)) - F ⊗ₖ tail) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [h]
  ext a b
  simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply]
  ring

/-- An outside scalar gauge multiplies the transition and the entire flux.
No cancellation or nonvanishing hypothesis is needed for this algebraic step. -/
theorem lift_scaled (Bnext B Fnext F : Matrix ι κ K)
    (M Mfirst : Matrix κ κ K) (T : Matrix ι ι K)
    (tail : Matrix τ τ K) (g : K)
    (h : Bnext * M = T * B + (Fnext * Mfirst - F)) :
    (Bnext ⊗ₖ (1 : Matrix τ τ K)) * (g • (M ⊗ₖ tail)) =
      (g • (T ⊗ₖ tail)) * (B ⊗ₖ (1 : Matrix τ τ K)) +
      ((g • (Fnext ⊗ₖ tail)) * (Mfirst ⊗ₖ (1 : Matrix τ τ K)) -
        g • (F ⊗ₖ tail)) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [lift Bnext B Fnext F M Mfirst T tail h]
  simp only [smul_add, smul_sub]
#print axioms lift
#print axioms lift_scaled
end JonesRec.Holonomic.TensorQuotientLift
