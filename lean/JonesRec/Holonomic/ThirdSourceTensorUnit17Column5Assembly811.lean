import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column5Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem combined_column5_aux (v N Y Z : K) (a : Fin 6 → K) (c : Fin 11 → K) :
    (∑ i, a i*coreWeight 0 v N Y Z (linearRows i) 5) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 5) =
    a 0*coreWeight 0 v N Y Z 5 5 +
    c 0*coreWeight 1 v N Y Z 1 5 +
    c 1*coreWeight 1 v N Y Z 3 5 +
    c 2*coreWeight 1 v N Y Z 5 5 := by
  have hl (i : Fin 6) : coreWeight 0 v N Y Z (linearRows i) 5 =
      if i = 0 then coreWeight 0 v N Y Z 5 5 else 0 := by
    by_cases h : i = 0
    · subst i; rfl
    rw [if_neg h]
    exact linear_tail v N Y Z i h
  have hz (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 5 =
      if i = 0 then coreWeight 1 v N Y Z 1 5 else
      if i = 1 then coreWeight 1 v N Y Z 3 5 else
      if i = 2 then coreWeight 1 v N Y Z 5 5 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h1 : i = 1
    · subst i; rfl
    by_cases h2 : i = 2
    · subst i; rfl
    rw [if_neg h0, if_neg h1, if_neg h2]
    exact zero_tail v N Y Z i h0 h1 h2
  simp_rw [hl,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ, Fin.ext_iff, add_assoc]
  exact Or.inl rfl

theorem combined_column5 (v N Y Z : K) : combined v N Y Z 5 =
    linearWeights v N Z 0*coreWeight 0 v N Y Z 5 5 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 5 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 5 +
    zeroWeights v N Z 2*coreWeight 1 v N Y Z 5 5 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact combined_column5_aux v N Y Z _ _
#print axioms combined_column5
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Assembly811
