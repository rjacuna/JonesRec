import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Exact generic two-state action used by the optional source producer. The
174 source bindings remain separate from this matrix arithmetic identity. -/
namespace JonesRec.Holonomic.ThirdSourceTensorRowAction
open Matrix
open scoped Kronecker BigOperators
variable {K : Type*} [CommSemiring K]
variable {ι κ : Type*} [Fintype ι]

def leaf (R S : K) : Matrix (Fin 2) (Fin 2) K := ![![R,S],![0,1]]

theorem even_action (u : ι × Fin 2 → K) (T : Matrix ι κ K) (R S : K) (j : κ) :
    (u ᵥ* (T ⊗ₖ leaf R S)) (j,0)=R*(∑ i : ι,u (i,0)*T i j) := by
  simp [vecMul,dotProduct,kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    leaf,←Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem odd_action (u : ι × Fin 2 → K) (T : Matrix ι κ K) (R S : K) (j : κ) :
    (u ᵥ* (T ⊗ₖ leaf R S)) (j,1)=
      S*(∑ i : ι,u (i,0)*T i j)+(∑ i : ι,u (i,1)*T i j) := by
  simp [vecMul,dotProduct,kronecker_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    leaf,mul_add,Finset.sum_add_distrib,←Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

#print axioms even_action
#print axioms odd_action
end JonesRec.Holonomic.ThirdSourceTensorRowAction
