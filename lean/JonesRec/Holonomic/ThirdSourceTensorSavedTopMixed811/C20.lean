import JonesRec.Holonomic.ThirdSourceTensorSavedTopMissingDenominator811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C08
import JonesRec.Holonomic.ThirdSourceTensorR11C5Actual811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C20
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceTensorNodeAffine811 ThirdSourceTensorPhi3Guard811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem denominator_factor (v N Z : K) : denominator20 v N Z=(-1 : K)*(2*Z - 1)*(-N^2 + Z)*(v*N - 1)^2*(v*N + 1)^2*(v^2*Z - 1)^2*(v^2*N - 1)^2*(v^2*N + 1)^2*(v^3*N^2 - 1)*(v^3*N^2 + 1) := by
  dsimp [denominator20,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem source_common_denominator (v N Z : K) : denominator8 v N Z =
    ThirdSourceTensorR11C5Arithmetic811.left_denominator2 v N 1 Z*(2*Z-1) := by
  dsimp [denominator8,ThirdSourceTensorSavedTopLiteral811.xs,
    ThirdSourceTensorR11C5Arithmetic811.left_denominator2,ThirdSourceTensorR11C5Arithmetic811.xs,
    Recon.PolynomialCircuit.eval]
  ring

theorem nested_common_denominator (v N Z : K) : denominator20 v N Z =
    denominator8 v N Z*(v^4*N^2-1) := by
  dsimp [denominator20,denominator8,ThirdSourceTensorSavedTopLiteral811.xs,
    Recon.PolynomialCircuit.eval]
  ring

theorem literal_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient20 v N Z=-(v^6*N^2/(v^4*N^2-1))*ThirdSourceTensorR11C5Actual811.coefficient 2 v N 1 Z-coefficient8 v N Z/N^2 := by
  have hl := ThirdSourceTensorSavedTopMissingDenominator811.left2_ne v N Z h hp
  change numerator20 v N Z/denominator20 v N Z =
    -(v^6*N^2/(v^4*N^2-1))*(ThirdSourceTensorR11C5Arithmetic811.left_numerator2 v N 1 Z /
      ThirdSourceTensorR11C5Arithmetic811.left_denominator2 v N 1 Z)-
    numerator8 v N Z/denominator8 v N Z/N^2
  rw [nested_common_denominator,source_common_denominator]
  field_simp [hl,hp.frame,h.N_ne,ThirdSourceTensorSavedTopIndexRatio811.color4_ne v N Z hp]
  dsimp [numerator20,numerator8,ThirdSourceTensorSavedTopLiteral811.xs,
    ThirdSourceTensorR11C5Arithmetic811.left_numerator2,
    ThirdSourceTensorR11C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  ring

theorem coefficient_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) (hs : v^2*N^2-Z ≠ 0) :
    coefficient20 v N Z=-v^4*(b1 v N Z/B v N Z)*ThirdSourceTensorR11C5Actual811.coefficient 2 v N 1 Z+v^4*ThirdSourceTensorR2C5Actual811.coefficient 4 v N 1 Z := by
  rw [literal_binding v N Z h hp,ThirdSourceTensorSavedTopScaled811.C08.coefficient_binding v N Z h hp,ThirdSourceTensorSavedTopIndexRatio811.b1_over_B v N Z h hp hs]
  field_simp [h.N_ne,h.v_ne,ThirdSourceTensorSavedTopIndexRatio811.color4_ne v N Z hp] <;> ring
#print axioms coefficient_binding
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C20
