import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column17Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem combined_column17_aux (v N Y Z : K) (b : Fin 6 → K) (c : Fin 11 → K) :
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) 17) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 17) =
    b 3*coreWeight 0 v N Y Z 17 17 +
    c 0*coreWeight 1 v N Y Z 1 17 +
    c 5*coreWeight 1 v N Y Z 11 17 +
    c 8*coreWeight 1 v N Y Z 17 17 := by
  have hb (i : Fin 6) : coreWeight 0 v N Y Z (linearRows i) 17 =
      if i = 3 then coreWeight 0 v N Y Z 17 17 else 0 := by
    by_cases h3 : i = 3
    · subst i; rfl
    · rw [if_neg h3]; exact linear_tail v N Y Z i h3
  have hc (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 17 =
      if i = 0 then coreWeight 1 v N Y Z 1 17 else
      if i = 5 then coreWeight 1 v N Y Z 11 17 else
      if i = 8 then coreWeight 1 v N Y Z 17 17 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h5 : i = 5
    · subst i; rfl
    by_cases h7 : i = 8
    · subst i; rfl
    rw [if_neg h0,if_neg h5,if_neg h7]
    exact zero_tail v N Y Z i h0 h5 h7
  simp_rw [hb,hc,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  rfl

theorem combined_column17 (v N Y Z : K) : combined v N Y Z 17 =
    linearWeights v N Z 3*coreWeight 0 v N Y Z 17 17 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 17 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 17 +
    zeroWeights v N Z 8*coreWeight 1 v N Y Z 17 17 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact combined_column17_aux v N Y Z _ _
#print axioms combined_column17
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Assembly811
