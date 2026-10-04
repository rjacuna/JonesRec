import JonesRec.Holonomic.ThirdSourceTensorSavedTopIndexRatio811
import JonesRec.Holonomic.ThirdSourceTensorR11C5Actual811

namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopCancellation811
open ThirdSourceTensorSavedTopIndexRatio811 ThirdSourceIndex811
open ThirdSourceTensorPhi3Guard811 ThirdSourceTensorNodeAffine811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem missing_denominator (v N Z : K) :
    ThirdSourceTensorR11C5Arithmetic811.left_denominator0 v N 1 Z =
      v^4*N^2*(N^2-Z)*(v^2*Z-1)^2*(v^6*N^4-1) := by
  dsimp [ThirdSourceTensorR11C5Arithmetic811.left_denominator0,
    ThirdSourceTensorR11C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  ring

theorem residue_denominator (v N Z : K) :
    ThirdSourceTensorR2C5Arithmetic811.left_denominator0 v N 1 Z =
      v^2*ThirdSourceTensorR11C5Arithmetic811.left_denominator0 v N 1 Z := by
  dsimp [ThirdSourceTensorR2C5Arithmetic811.left_denominator0,
    ThirdSourceTensorR2C5Arithmetic811.xs,ThirdSourceTensorR11C5Arithmetic811.left_denominator0,
    ThirdSourceTensorR11C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  ring

theorem common_numerator (v N Z : K) :
    ThirdSourceTensorR11C5Arithmetic811.left_numerator0 v N 1 Z =
      ThirdSourceTensorR2C5Arithmetic811.left_numerator0 v N 1 Z := by
  dsimp [ThirdSourceTensorR11C5Arithmetic811.left_numerator0,
    ThirdSourceTensorR11C5Arithmetic811.xs,ThirdSourceTensorR2C5Arithmetic811.left_numerator0,
    ThirdSourceTensorR2C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]

theorem missing_odd_coefficient (v N Z : K) (h : Regular v N 1 Z) :
    ThirdSourceTensorR11C5Actual811.coefficient 0 v N 1 Z =
      v^2*ThirdSourceTensorR2C5Actual811.coefficient 0 v N 1 Z := by
  have hd : ThirdSourceTensorR11C5Arithmetic811.left_denominator0 v N 1 Z ≠ 0 := by
    rw [missing_denominator]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h.v_ne)
      (pow_ne_zero 2 h.N_ne)) h.interior) (pow_ne_zero 2 h.self)) h.color3
  change ThirdSourceTensorR11C5Arithmetic811.left_numerator0 v N 1 Z /
      ThirdSourceTensorR11C5Arithmetic811.left_denominator0 v N 1 Z =
    v^2*(ThirdSourceTensorR2C5Arithmetic811.left_numerator0 v N 1 Z /
      ThirdSourceTensorR2C5Arithmetic811.left_denominator0 v N 1 Z)
  rw [residue_denominator,common_numerator]
  field_simp [hd,h.v_ne]

#print axioms missing_odd_coefficient
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopCancellation811
