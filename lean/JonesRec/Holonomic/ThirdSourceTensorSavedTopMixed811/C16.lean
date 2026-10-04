import JonesRec.Holonomic.ThirdSourceTensorSavedTopAffine811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C03
import JonesRec.Holonomic.ThirdSourceTensorSavedTopIndexRatio811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C16
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceTensorNodeAffine811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem denominator_factor (v N Z : K) : denominator16 v N Z=(-1 : K)*(2*Z - 1)*(N)^2*(v)^4*(-N^2 + Z)*(v^2*Z - 1)^2 := by
  dsimp [denominator16,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem literal_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient16 v N Z=coefficient0 v N Z+(v^2-v^4*N^2)*a1 v N Z-coefficient3 v N Z/N^2 := by
  rw [ThirdSourceTensorSavedTopIndexRatio811.a1_binding v N Z h]
  unfold coefficient16 coefficient0 coefficient3
  rw [denominator_factor,ThirdSourceTensorSavedTopScaled811.C03.denominator_factor,ThirdSourceTensorSavedTopAffine811.denominator0_factor]
  have hi : -N^2+Z ≠ 0 := by
    intro hz
    apply h.interior
    linear_combination -hz
  field_simp [h.N_ne,h.v_ne,h.self,h.interior,hi,hp.frame]
  dsimp [numerator16,numerator3,numerator0,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem coefficient_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient16 v N Z=a0 v N Z+v^2*a1 v N Z+v^4*ThirdSourceTensorR2C4Actual811.coefficient 1 v N 1 Z := by
  rw [literal_binding v N Z h hp,ThirdSourceTensorSavedTopAffine811.coefficient0_binding v N Z h,ThirdSourceTensorSavedTopScaled811.C03.coefficient_binding v N Z h hp]
  field_simp [h.N_ne,h.v_ne] <;> ring
#print axioms coefficient_binding
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C16
