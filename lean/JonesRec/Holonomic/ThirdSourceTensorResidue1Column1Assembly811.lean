import JonesRec.Holonomic.ThirdSourceTensorResidue1Column1Bindings811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Column1Assembly811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem linear_zero (v N Y Z : K) (i : Fin 4) : coreWeight 0 v N Y Z (linearRows i) 1=0 := by
  fin_cases i
  all_goals first | change (0:K)*_ - 0=0 | change (_*(0:K))*_ - 0=0
  all_goals simp

theorem zero_tail (v N Y Z : K) (i : Fin 3) (hi : i≠0) : coreWeight 1 v N Y Z (zeroRows i) 1=0 := by
  fin_cases i
  · exact False.elim (hi rfl)
  all_goals change (_*(0:K))*_ - 0=0
  all_goals simp

theorem combined_aux (v N Y Z : K) (a : Fin 20→K) (c : Fin 3→K) :
    (∑ i, a i * coreSelected v N Y (selectedRows i) 1) +
    (∑ i, c i * coreWeight 1 v N Y Z (zeroRows i) 1) =
    a 3*coreSelected v N Y 6 1 + a 11*coreSelected v N Y 28 1 + c 0*coreWeight 1 v N Y Z 2 1 := by
  have hs (i : Fin 20) : coreSelected v N Y (selectedRows i) 1=
    if i=3 then coreSelected v N Y 6 1 else if i=11 then coreSelected v N Y 28 1 else 0 := by
    fin_cases i <;> rfl
  have hz (i : Fin 3) : coreWeight 1 v N Y Z (zeroRows i) 1=
    if i=0 then coreWeight 1 v N Y Z 2 1 else 0 := by
    by_cases hi : i=0
    · subst i; rfl
    rw [if_neg hi]
    exact zero_tail v N Y Z i hi
  simp_rw [hs,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  ring_nf
  change a 3*coreSelected v N Y 6 1 + a 11*coreSelected v N Y 28 1 + c 0*coreWeight 1 v N Y Z 2 1 =
    coreSelected v N Y 6 1*a 3 + coreSelected v N Y 28 1*a 11 + c 0*coreWeight 1 v N Y Z 2 1
  ring

theorem actual_combined (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 1=0 := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  rw [combined_aux,ThirdSourceTensorResidue1Column1Bindings811.selected6,
    ThirdSourceTensorResidue1Column1Bindings811.selected28,ThirdSourceTensorResidue1Column1Bindings811.zero2]
  rw [ThirdSourceTensorR1C1Actual811.literal_selectedCoefficient6_binding,
    ThirdSourceTensorR1C1Actual811.literal_selectedCoefficient28_binding,
    ThirdSourceTensorR1C1Actual811.literal_zeroCoefficient2_binding]
  exact ThirdSourceTensorR1C1Actual811.actual_coefficient1_1_at v n k2 k3 hk

#print axioms actual_combined
#print axioms combined_aux
#print axioms linear_zero
#print axioms zero_tail
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Column1Assembly811
