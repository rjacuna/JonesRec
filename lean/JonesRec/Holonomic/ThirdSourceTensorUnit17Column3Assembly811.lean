import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column3Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C3
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem linear_zero3 (v N Y Z : K) (i : Fin 6) :
    coreWeight 0 v N Y Z (linearRows i) 3 = 0 := by
  fin_cases i
  all_goals
    first | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
    simp

theorem zero_tail3 (v N Y Z : K) (i : Fin 11) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    coreWeight 1 v N Y Z (zeroRows i) 3 = 0 := by
  fin_cases i
  · exact False.elim (h0 rfl)
  · exact False.elim (h1 rfl)
  all_goals
    first | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
    simp

theorem combined_column3_aux (v N Y Z : K) (a : Fin 10 → K) (c : Fin 11 → K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 3) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 3) =
    a 1*coreSelected v N Y 30 3 +
    a 6*coreSelected v N Y 46 3 +
    c 0*coreWeight 1 v N Y Z 1 3 +
    c 1*coreWeight 1 v N Y Z 3 3 := by
  have hs (i : Fin 10) : coreSelected v N Y (selectedRows i) 3 =
      if i = 1 then coreSelected v N Y 30 3 else
      if i = 6 then coreSelected v N Y 46 3 else 0 := by
    fin_cases i <;> rfl
  have hz (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 3 =
      if i = 0 then coreWeight 1 v N Y Z 1 3 else
      if i = 1 then coreWeight 1 v N Y Z 3 3 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h1 : i = 1
    · subst i; rfl
    rw [if_neg h0, if_neg h1]
    exact zero_tail3 v N Y Z i h0 h1
  simp_rw [hs,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ, Fin.ext_iff, add_assoc]
  exact Or.inl rfl

theorem combined_column3 (v N Y Z : K) : combined v N Y Z 3 =
    selectedWeights v N Z 1*coreSelected v N Y 30 3 +
    selectedWeights v N Z 6*coreSelected v N Y 46 3 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 3 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 3 := by
  unfold combined
  simp_rw [linear_zero3,mul_zero,Finset.sum_const_zero,add_zero]
  exact combined_column3_aux v N Y Z _ _

theorem actual_combined_column3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 3 =
      0 := by
  rw [combined_column3]
  rw [column3_selected30 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column3_selected46 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column3_zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column3_zero3 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms combined_column3
#print axioms actual_combined_column3
#print axioms linear_zero3
#print axioms zero_tail3
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column3Assembly811
