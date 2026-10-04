import JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
import JonesRec.Holonomic.ThirdSourceTensorPhi3Guard811
import JonesRec.Holonomic.ThirdSourceGuard811

namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopIndexRatio811
open ThirdSourceTensorNodeAffine811 ThirdSourceTensorPhi3Guard811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem a1_binding (v N Z : K) (h : Regular v N 1 Z) :
    a1 v N Z = -Z*(v^2*N^2-Z)/((N^2-Z)*(v^2*Z-1)^2) := by
  have ht := ThirdSourceTensorR2C4Actual811.actual_target v N 1 Z h (one_ne_zero : (1 : K) ≠ 0)
  simp only [div_one] at ht
  rw [← ht,ThirdSourceTensorR2C4Actual811.right_denominator4_factor]
  dsimp [ThirdSourceTensorR2C4Arithmetic811.right_numerator4,
    ThirdSourceTensorR2C4Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring

theorem color4_ne (v N Z : K) (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    v^4*N^2-1 ≠ 0 := by
  convert mul_ne_zero hp.color2Minus hp.color2Plus using 1 <;> ring

theorem leaf_ne (v N Z : K) (h : Regular v N 1 Z) (hs : v^2*N^2-Z ≠ 0) :
    leafFlat v N Z 1 1 ≠ 0 := by
  change (v^2*N^2-Z)*(v^4*N^2*Z-1)/(N^2*Z*v*(v^2-1)^2) ≠ 0
  exact div_ne_zero (mul_ne_zero hs h.mixed)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne)
      (pow_ne_zero _ h.quantum))

theorem B_ne (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) (hs : v^2*N^2-Z ≠ 0) :
    B v N Z ≠ 0 := by
  rw [B_factor v N Z h]
  exact mul_ne_zero (mul_ne_zero (index_ne v N Z h) (leaf_ne v N Z h hs))
    (div_ne_zero (mul_ne_zero hs (color4_ne v N Z hp))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne)
        (pow_ne_zero _ h.quantum)) h.color3))

theorem b1_over_B (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) (hs : v^2*N^2-Z ≠ 0) :
    b1 v N Z/B v N Z = v^2*N^2/(v^4*N^2-1) := by
  rw [B_factor v N Z h]
  unfold b1
  field_simp [index_ne v N Z h,leaf_ne v N Z h hs,hs,color4_ne v N Z hp,
    h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.color3] <;> ring

#print axioms a1_binding
#print axioms B_ne
#print axioms b1_over_B
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopIndexRatio811
