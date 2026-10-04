import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Support
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.SelectedSupport
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column1Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem linear_zero1 (v N Y Z : K) (i : Fin 6) :
    coreWeight 0 v N Y Z (linearRows i) 1 = 0 := by
  fin_cases i
  all_goals
    first | change (0:K)*_ - 0 = 0 | change (_*(0:K))*_ - 0 = 0
    simp

theorem zero_tail1 (v N Y Z : K) (i : Fin 11) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    coreWeight 1 v N Y Z (zeroRows i) 1 = 0 := by
  have he : zeroRows i = finProdFinEquiv (i,(1:Fin 2)) := by fin_cases i <;> rfl
  rw [he]
  exact Support.odd_rows_zero v N Y Z i h0 h1

theorem combined_column1_aux (v N Y Z : K) (a : Fin 10 → K) (c : Fin 11 → K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 1) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 1) =
    a 0*coreSelected v N Y 28 1 +
    a 5*coreSelected v N Y 44 1 +
    c 0*coreWeight 1 v N Y Z 1 1 +
    c 1*coreWeight 1 v N Y Z 3 1 := by
  have hs (i : Fin 10) : coreSelected v N Y (selectedRows i) 1 =
      if i = 0 then coreSelected v N Y 28 1 else
      if i = 5 then coreSelected v N Y 44 1 else 0 := by
    fin_cases i <;> rfl
  have hz (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 1 =
      if i = 0 then coreWeight 1 v N Y Z 1 1 else
      if i = 1 then coreWeight 1 v N Y Z 3 1 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h1 : i = 1
    · subst i; rfl
    rw [if_neg h0, if_neg h1]
    exact zero_tail1 v N Y Z i h0 h1
  simp_rw [hs,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ, Fin.ext_iff, add_assoc]
  exact Or.inl rfl

theorem combined_column1 (v N Y Z : K) : combined v N Y Z 1 =
    selectedWeights v N Z 0*coreSelected v N Y 28 1 +
    selectedWeights v N Z 5*coreSelected v N Y 44 1 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 1 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 1 := by
  unfold combined
  simp_rw [linear_zero1,mul_zero,Finset.sum_const_zero,add_zero]
  exact combined_column1_aux v N Y Z _ _

theorem actual_combined_column1 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 1 =
      ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) := by
  rw [combined_column1]
  rw [column1_selected28 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column1_selected44 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column1_zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    column1_zero3 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms combined_column1
#print axioms actual_combined_column1
#print axioms linear_zero1
#print axioms zero_tail1
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column1Assembly811
