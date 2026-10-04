import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column15Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem combined_column15_aux (v N Y Z : K) (b : Fin 6 → K) (c : Fin 11 → K) :
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) 15) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 15) =
    b 2*coreWeight 0 v N Y Z 15 15 +
    c 0*coreWeight 1 v N Y Z 1 15 +
    c 4*coreWeight 1 v N Y Z 9 15 +
    c 5*coreWeight 1 v N Y Z 11 15 +
    c 6*coreWeight 1 v N Y Z 13 15 +
    c 7*coreWeight 1 v N Y Z 15 15 := by
  have hb (i : Fin 6) : coreWeight 0 v N Y Z (linearRows i) 15 =
      if i = 2 then coreWeight 0 v N Y Z 15 15 else 0 := by
    by_cases h2 : i = 2
    · subst i; rfl
    · rw [if_neg h2]; exact linear_tail v N Y Z i h2
  have hc (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 15 =
      if i = 0 then coreWeight 1 v N Y Z 1 15 else
      if i = 4 then coreWeight 1 v N Y Z 9 15 else
      if i = 5 then coreWeight 1 v N Y Z 11 15 else
      if i = 6 then coreWeight 1 v N Y Z 13 15 else
      if i = 7 then coreWeight 1 v N Y Z 15 15 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h4 : i = 4
    · subst i; rfl
    by_cases h5 : i = 5
    · subst i; rfl
    by_cases h6 : i = 6
    · subst i; rfl
    by_cases h7 : i = 7
    · subst i; rfl
    rw [if_neg h0,if_neg h4,if_neg h5,if_neg h6,if_neg h7]
    exact zero_tail v N Y Z i h0 h4 h5 h6 h7
  simp_rw [hb,hc,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  rfl

theorem combined_column15 (v N Y Z : K) : combined v N Y Z 15 =
    linearWeights v N Z 2*coreWeight 0 v N Y Z 15 15 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 15 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 15 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 15 +
    zeroWeights v N Z 6*coreWeight 1 v N Y Z 13 15 +
    zeroWeights v N Z 7*coreWeight 1 v N Y Z 15 15 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact combined_column15_aux v N Y Z _ _
#print axioms combined_column15
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column15Assembly811
