import JonesRec.Holonomic.ThirdSourceTensorResidue1Recipe811
import JonesRec.Holonomic.ThirdSourceTensorScalarSupport811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Tail811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem selected_tail (v N Y : K) (j : Fin 22) (hj : 8≤j.val) (i : Fin 20) :
    coreSelected v N Y (selectedRows i) j=0 := by
  have hc : (coreCoordinates (selectedRows i)).2.val<8 := by
    fin_cases i <;> decide
  unfold coreSelected
  rw [if_neg]
  intro h
  have hv := congrArg Fin.val h
  omega

theorem primitive_tail (kind : Fin 2) (v N Y Z : K) (r j : Fin 22)
    (hr : 2≤r.val) (hr' : r.val<8) (hj : 8≤j.val) : coreWeight kind v N Y Z r j=0 := by
  fin_cases r <;> fin_cases j
  all_goals norm_num at *
  all_goals exact coreWeight_zero_of_scalar_support kind v N Y Z _ _ (by decide) (by decide)

theorem actual_combined_tail (v N Y Z : K) (j : Fin 22) (hj : 8≤j.val) :
    combined v N Y Z j=0 := by
  have hl (i : Fin 4) : coreWeight 0 v N Y Z (linearRows i) j=0 := by
    apply primitive_tail 0 v N Y Z _ j _ _ hj
    all_goals fin_cases i <;> decide
  have hz (i : Fin 3) : coreWeight 1 v N Y Z (zeroRows i) j=0 := by
    apply primitive_tail 1 v N Y Z _ j _ _ hj
    all_goals fin_cases i <;> decide
  simp only [combined,selected_tail v N Y j hj,hl,hz,mul_zero,Finset.sum_const_zero,add_zero]
#print axioms selected_tail
#print axioms primitive_tail
#print axioms actual_combined_tail
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Tail811
