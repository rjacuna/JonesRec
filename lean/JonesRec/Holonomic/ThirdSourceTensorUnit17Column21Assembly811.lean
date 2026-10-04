import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column21Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem combined_column21_aux (v N Y Z : K) (b : Fin 6 → K) (c : Fin 11 → K) :
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) 21) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 21) =
    b 5*coreWeight 0 v N Y Z 21 21 +
    c 4*coreWeight 1 v N Y Z 9 21 +
    c 10*coreWeight 1 v N Y Z 21 21 := by
  have hb (i : Fin 6) : coreWeight 0 v N Y Z (linearRows i) 21 =
      if i = 5 then coreWeight 0 v N Y Z 21 21 else 0 := by
    by_cases hl : i = 5
    · subst i; rfl
    · rw [if_neg hl]; exact linear_tail v N Y Z i hl
  have hc (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 21 =
      if i = 4 then coreWeight 1 v N Y Z 9 21 else
      if i = 10 then coreWeight 1 v N Y Z 21 21 else 0 := by
    by_cases h4 : i = 4
    · subst i; rfl
    by_cases h10 : i = 10
    · subst i; rfl
    rw [if_neg h4,if_neg h10]
    exact zero_tail v N Y Z i h4 h10
  simp_rw [hb,hc,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  rfl

theorem combined_column21 (v N Y Z : K) : combined v N Y Z 21 =
    linearWeights v N Z 5*coreWeight 0 v N Y Z 21 21 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 21 +
    zeroWeights v N Z 10*coreWeight 1 v N Y Z 21 21 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact combined_column21_aux v N Y Z _ _
#print axioms combined_column21
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Assembly811
