import JonesRec.Holonomic.ThirdSourceTensorCanonicalSupport811
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Support811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def selectedRows : Fin 10 → Fin 65 := ![28,30,34,36,38,44,46,52,54,56]
def linearRows : Fin 6 → Fin 22 := ![5,7,15,17,19,21]
def zeroRows : Fin 11 → Fin 22 := ![1,3,5,7,9,11,13,15,17,19,21]

theorem selected_even (v N Y : K) (i : Fin 10) (j : Fin 11) :
    coreSelected v N Y (selectedRows i) (finProdFinEquiv (j,(0:Fin 2))) = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem linear_even (v N Y Z : K) (i : Fin 6) (j : Fin 11) :
    coreWeight 0 v N Y Z (linearRows i) (finProdFinEquiv (j,(0:Fin 2))) = 0 := by
  apply coreWeight_lower_leaf_zero
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

theorem zero_even (v N Y Z : K) (i j : Fin 11) :
    coreWeight 1 v N Y Z (zeroRows i) (finProdFinEquiv (j,(0:Fin 2))) = 0 := by
  apply coreWeight_lower_leaf_zero
  · fin_cases i <;> rfl
  · fin_cases j <;> rfl

/-- All even columns vanish structurally for arbitrary recovery weights. -/
theorem even_combination (v N Y Z : K) (a : Fin 10 → K)
    (b : Fin 6 → K) (c : Fin 11 → K) (j : Fin 11) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) (finProdFinEquiv (j,(0:Fin 2)))) +
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) (finProdFinEquiv (j,(0:Fin 2)))) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) (finProdFinEquiv (j,(0:Fin 2)))) = 0 := by
  simp only [selected_even,linear_even,zero_even,mul_zero,Finset.sum_const_zero,add_zero]
#print axioms even_combination
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Support811
