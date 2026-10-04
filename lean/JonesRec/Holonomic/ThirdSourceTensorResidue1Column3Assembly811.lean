import JonesRec.Holonomic.ThirdSourceTensorResidue1Column3Bindings811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Column3Assembly811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem linear_zero (v N Y Z : K) (i : Fin 4) : coreWeight 0 v N Y Z (linearRows i) 3=0 := by
  fin_cases i
  all_goals first | change (0:K)*_ - 0=0 | change (_*(0:K))*_ - 0=0
  all_goals simp

theorem zero_tail (v N Y Z : K) (i : Fin 3) (hi : i≠0) : coreWeight 1 v N Y Z (zeroRows i) 3=0 := by
  fin_cases i
  · exact False.elim (hi rfl)
  all_goals change (_*(0:K))*_ - 0=0
  all_goals simp

theorem combined_aux (v N Y Z : K) (a : Fin 20→K) (c : Fin 3→K) :
    (∑ i, a i * coreSelected v N Y (selectedRows i) 3) +
    (∑ i, c i * coreWeight 1 v N Y Z (zeroRows i) 3) =
    a 5*coreSelected v N Y 8 3 + a 13*coreSelected v N Y 30 3 + c 0*coreWeight 1 v N Y Z 2 3 := by
  have hs (i : Fin 20) : coreSelected v N Y (selectedRows i) 3=
    if i=5 then coreSelected v N Y 8 3 else if i=13 then coreSelected v N Y 30 3 else 0 := by
    fin_cases i <;> rfl
  have hz (i : Fin 3) : coreWeight 1 v N Y Z (zeroRows i) 3=
    if i=0 then coreWeight 1 v N Y Z 2 3 else 0 := by
    by_cases hi : i=0
    · subst i; rfl
    rw [if_neg hi]
    exact zero_tail v N Y Z i hi
  simp_rw [hs,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  ring_nf
  change a 5*coreSelected v N Y 8 3 + a 13*coreSelected v N Y 30 3 + c 0*coreWeight 1 v N Y Z 2 3 =
    coreSelected v N Y 8 3*a 5 + coreSelected v N Y 30 3*a 13 + c 0*coreWeight 1 v N Y Z 2 3
  ring

theorem actual_combined (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 3=
      ThirdSourceTensorNodeAffine811.b1 v (v^n) ((v^k3)^2)/((v^k2)^2) := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  rw [combined_aux,ThirdSourceTensorResidue1Column3Bindings811.selected8,
    ThirdSourceTensorResidue1Column3Bindings811.selected30,ThirdSourceTensorResidue1Column3Bindings811.zero2]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C3.ActualCoefficient.actual_coefficient v n k2 k3 hk

#print axioms actual_combined
#print axioms combined_aux
#print axioms linear_zero
#print axioms zero_tail
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Column3Assembly811
