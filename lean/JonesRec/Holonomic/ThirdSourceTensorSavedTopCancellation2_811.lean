import JonesRec.Holonomic.ThirdSourceTensorSavedTopCancellation811

namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopCancellation2_811
open ThirdSourceTensorSavedTopIndexRatio811 ThirdSourceTensorSavedTopCancellation811
open ThirdSourceTensorPhi3Guard811 ThirdSourceTensorNodeAffine811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem b1_literal (v N Z : K) (h : Regular v N 1 Z) :
    b1 v N Z = -(v^2*N^2-Z)^2/((N^2-Z)*(v^2*Z-1)^2*(v^6*N^4-1)) := by
  have ht := ThirdSourceTensorR2C5Actual811.actual_target v N 1 Z h (one_ne_zero : (1 : K) ≠ 0)
  simp only [div_one] at ht
  rw [←ht,ThirdSourceTensorR2C5Actual811.right_denominator5_factor]
  dsimp [ThirdSourceTensorR2C5Arithmetic811.right_numerator5,
    ThirdSourceTensorR2C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring

theorem residue_factor (v N Z : K) (h : Regular v N 1 Z) :
    ThirdSourceTensorR2C5Actual811.coefficient 0 v N 1 Z =
      b1 v N Z*(v^4*N^2-1)^2/(v^6*N^2) := by
  change ThirdSourceTensorR2C5Arithmetic811.left_numerator0 v N 1 Z /
    ThirdSourceTensorR2C5Arithmetic811.left_denominator0 v N 1 Z = _
  rw [residue_denominator,missing_denominator,b1_literal v N Z h]
  field_simp [h.v_ne,h.N_ne,h.interior,h.self,h.color3]
  dsimp [ThirdSourceTensorR2C5Arithmetic811.left_numerator0,
    ThirdSourceTensorR2C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  ring

theorem residue_B (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) (hs : v^2*N^2-Z ≠ 0) :
    ThirdSourceTensorR2C5Actual811.coefficient 0 v N 1 Z =
      B v N Z*(v^4*N^2-1)/v^4 := by
  have hb := (div_eq_iff (B_ne v N Z h hp hs)).mp (b1_over_B v N Z h hp hs)
  rw [residue_factor v N Z h,hb]
  field_simp [h.v_ne,h.N_ne,color4_ne v N Z hp] <;> ring

theorem selected_third_odd_zero (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) (hs : v^2*N^2-Z ≠ 0) :
    B v N Z-v^4*(b1 v N Z/B v N Z)*ThirdSourceTensorR11C5Actual811.coefficient 0 v N 1 Z+
      v^4*ThirdSourceTensorR2C5Actual811.coefficient 0 v N 1 Z = 0 := by
  rw [missing_odd_coefficient v N Z h,residue_B v N Z h hp hs,b1_over_B v N Z h hp hs]
  field_simp [h.v_ne,color4_ne v N Z hp] <;> ring

#print axioms residue_B
#print axioms selected_third_odd_zero
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopCancellation2_811
