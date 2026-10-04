import JonesRec.Holonomic.ThirdSourceTensorUnit17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column9Support811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Column9Assembly811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column9Support811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem combined_column9_aux (v N Y Z : K) (a : Fin 10 → K) (c : Fin 11 → K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 9) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 9) =
    a 2*coreSelected v N Y 34 9 +
    a 7*coreSelected v N Y 52 9 +
    c 0*coreWeight 1 v N Y Z 1 9 +
    c 4*coreWeight 1 v N Y Z 9 9 +
    c 5*coreWeight 1 v N Y Z 11 9 +
    c 6*coreWeight 1 v N Y Z 13 9 := by
  have hs (i : Fin 10) : coreSelected v N Y (selectedRows i) 9 =
      if i = 2 then coreSelected v N Y 34 9 else
      if i = 7 then coreSelected v N Y 52 9 else 0 := by
    fin_cases i <;> rfl
  have hz (i : Fin 11) : coreWeight 1 v N Y Z (zeroRows i) 9 =
      if i = 0 then coreWeight 1 v N Y Z 1 9 else
      if i = 4 then coreWeight 1 v N Y Z 9 9 else
      if i = 5 then coreWeight 1 v N Y Z 11 9 else
      if i = 6 then coreWeight 1 v N Y Z 13 9 else 0 := by
    by_cases h0 : i = 0
    · subst i; rfl
    by_cases h4 : i = 4
    · subst i; rfl
    by_cases h5 : i = 5
    · subst i; rfl
    by_cases h6 : i = 6
    · subst i; rfl
    rw [if_neg h0, if_neg h4, if_neg h5, if_neg h6]
    exact zero_tail v N Y Z i h0 h4 h5 h6
  simp_rw [hs,hz,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ, Fin.ext_iff, add_assoc]
  rfl

theorem combined_column9 (v N Y Z : K) : combined v N Y Z 9 =
    selectedWeights v N Z 2*coreSelected v N Y 34 9 +
    selectedWeights v N Z 7*coreSelected v N Y 52 9 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 9 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 9 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 9 +
    zeroWeights v N Z 6*coreWeight 1 v N Y Z 13 9 := by
  unfold combined
  simp_rw [linear_zero,mul_zero,Finset.sum_const_zero,add_zero]
  exact combined_column9_aux v N Y Z _ _

#print axioms combined_column9
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Column9Assembly811
