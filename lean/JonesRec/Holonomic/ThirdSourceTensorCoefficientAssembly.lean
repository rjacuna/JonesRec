import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Lift a reduced coefficient identity through a shared two-state leaf.
This algebraic lemma does not supply concrete serialized matrix bindings. -/
namespace JonesRec.Holonomic.ThirdSourceTensorCoefficientAssembly
open Matrix
open scoped Kronecker
variable {K : Type*} [CommSemiring K]
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]

theorem two_primitive_lift (B : Matrix ι κ K) (M : Matrix κ κ K)
    (T : Matrix ι ι K) (A C : Matrix ι κ K) (L Z : Matrix κ κ K)
    (leaf : Matrix τ τ K) (h : B*M=T*B+A*L+C*Z) :
    (B ⊗ₖ (1 : Matrix τ τ K)) * (M ⊗ₖ leaf) =
      (T ⊗ₖ leaf) * (B ⊗ₖ (1 : Matrix τ τ K)) +
        (A ⊗ₖ leaf) * (L ⊗ₖ (1 : Matrix τ τ K)) +
        (C ⊗ₖ leaf) * (Z ⊗ₖ (1 : Matrix τ τ K)) := by
  rw [←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul,←mul_kronecker_mul]
  simp only [one_mul,mul_one]
  rw [h,add_kronecker,add_kronecker]

#print axioms two_primitive_lift
end JonesRec.Holonomic.ThirdSourceTensorCoefficientAssembly
