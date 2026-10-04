import JonesRec.Holonomic.ThirdSourceTensorSavedTopAffine811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C02
import JonesRec.Holonomic.ThirdSourceTensorSavedTopIndexRatio811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C09
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceTensorNodeAffine811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem denominator_factor (v N Z : K) : denominator9 v N Z=(-1 : K)*(2*Z - 1)*(N)^2*(v)^4*(-N^2 + Z)*(v^2*Z - 1)^2 := by
  dsimp [denominator9,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem literal_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient9 v N Z=coefficient0 v N Z+(v^2-v^4*N^2)*a1 v N Z+coefficient2 v N Z/(v^2*N^2) := by
  rw [ThirdSourceTensorSavedTopIndexRatio811.a1_binding v N Z h]
  unfold coefficient9 coefficient0 coefficient2
  rw [denominator_factor,ThirdSourceTensorSavedTopScaled811.C02.denominator_factor,ThirdSourceTensorSavedTopAffine811.denominator0_factor]
  have hi : -N^2+Z ≠ 0 := by
    intro hz
    apply h.interior
    linear_combination -hz
  field_simp [h.N_ne,h.v_ne,h.self,h.interior,hi,hp.frame]
  dsimp [numerator9,numerator2,numerator0,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem coefficient_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient9 v N Z=a0 v N Z+v^2*a1 v N Z-v^2*ThirdSourceTensorR2C4Actual811.coefficient 0 v N 1 Z := by
  rw [literal_binding v N Z h hp,ThirdSourceTensorSavedTopAffine811.coefficient0_binding v N Z h,ThirdSourceTensorSavedTopScaled811.C02.coefficient_binding v N Z h hp]
  field_simp [h.N_ne,h.v_ne] <;> ring
#print axioms coefficient_binding
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C09
