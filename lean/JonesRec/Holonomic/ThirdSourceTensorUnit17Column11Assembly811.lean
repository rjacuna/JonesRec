import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column11Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column11_aux (v N Y Z : K) (a : Fin 10 → K) (c : Fin 11 → K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 11) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 11) =
    a 3*coreSelected v N Y 36 11 +
    a 8*coreSelected v N Y 54 11 +
    c 0*coreWeight 1 v N Y Z 1 11 +
    c 5*coreWeight 1 v N Y Z 11 11 := by
  have hs (i : Fin 10) : coreSelected v N Y (selectedRows i) 11 =
      if i = 3 then coreSelected v N Y 36 11 else
      if i = 8 then coreSelected v N Y 54 11 else 0 := by
    fin_cases i <;> rfl
  have hz (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 11 =
      if i = 0 then coreWeight 1 v N Y Z 1 11 else
      if i = 5 then coreWeight 1 v N Y Z 11 11 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h5 : i = 5
    · subst i; rfl
    rw [if_neg h0, if_neg h5]
    exact zero_tail v N Y Z i h0 h5
  simp_rw [hs,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ, Fin.ext_iff, add_assoc]
  rfl

theorem combined_column11 (v N Y Z : K) : combined v N Y Z 11 =
    selectedWeights v N Z 3*coreSelected v N Y 36 11 +
    selectedWeights v N Z 8*coreSelected v N Y 54 11 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 11 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 11 := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact combined_column11_aux v N Y Z _ _

#print axioms combined_column11
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column11Assembly811
