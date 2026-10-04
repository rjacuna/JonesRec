import JonesRec.Holonomic.ThirdSourceTensorSavedTopIndexRatio811
import JonesRec.Holonomic.ThirdSourceTensorR11C5Arithmetic811

namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopMissingDenominator811
open ThirdSourceTensorSavedTopIndexRatio811 ThirdSourceIndex811
open ThirdSourceTensorR11C5Arithmetic811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false

theorem common_ne (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) : D v N 1 Z ≠ 0 := by
  have hm : ThirdSourceMoments811.Regular v N 1 :=
    ⟨h.v_ne,h.N_ne,by simpa using color4_ne v N Z hp,by simpa using h.quantum⟩
  rw [D_binding]
  exact ThirdSourceTensorR11C5CommonGuard811.common_ne v N 1 Z h hm one_ne_zero hp

theorem left1_ne (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) : left_denominator1 v N 1 Z ≠ 0 := by
  have hd := common_ne v N Z h hp
  rw [← denominator1_binding] at hd
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1

theorem left2_ne (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) : left_denominator2 v N 1 Z ≠ 0 := by
  have hd := common_ne v N Z h hp
  rw [← denominator2_binding] at hd
  exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1

#print axioms left1_ne
#print axioms left2_ne
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopMissingDenominator811
