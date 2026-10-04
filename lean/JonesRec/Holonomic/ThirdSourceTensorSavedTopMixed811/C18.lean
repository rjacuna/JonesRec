import JonesRec.Holonomic.ThirdSourceTensorSavedTopMissingDenominator811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C06
import JonesRec.Holonomic.ThirdSourceTensorR11C5Actual811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C18
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceTensorNodeAffine811 ThirdSourceTensorPhi3Guard811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem denominator_factor (v N Z : K) : denominator18 v N Z=(-1 : K)*(2*Z - 1)*(N)^2*(-N^2 + Z)*(v*N - 1)^2*(v*N + 1)^2*(v^2*Z - 1)^2*(v^2*N - 1)^2*(v^2*N + 1)^2*(v^3*N^2 - 1)*(v^3*N^2 + 1) := by
  dsimp [denominator18,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem literal_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient18 v N Z=-(v^6*N^2/(v^4*N^2-1))*ThirdSourceTensorR11C5Actual811.coefficient 1 v N 1 Z-coefficient6 v N Z/N^2 := by
  have hi : -N^2+Z ≠ 0 := by
    intro hz
    apply h.interior
    linear_combination -hz
  have hd : denominator18 v N Z ≠ 0 := by
    rw [denominator_factor]
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne | exact h.N_ne | exact h.self | exact hp.frame | exact hp.colorPlus | exact hp.colorMinus | exact hp.color2Plus | exact hp.color2Minus | exact hp.oddPlus | exact hp.oddMinus | exact hi | solve | norm_num
  have hdc : denominator6 v N Z ≠ 0 := by
    rw [ThirdSourceTensorSavedTopScaled811.C06.denominator_factor]
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne | exact h.N_ne | exact h.self | exact hp.frame | exact hp.colorPlus | exact hp.colorMinus | exact hp.color2Plus | exact hp.color2Minus | exact hp.oddPlus | exact hp.oddMinus | exact hi | solve | norm_num
  have hl := ThirdSourceTensorSavedTopMissingDenominator811.left1_ne v N Z h hp
  change numerator18 v N Z/denominator18 v N Z=-(v^6*N^2/(v^4*N^2-1))*(ThirdSourceTensorR11C5Arithmetic811.left_numerator1 v N 1 Z/ThirdSourceTensorR11C5Arithmetic811.left_denominator1 v N 1 Z)-numerator6 v N Z/denominator6 v N Z/N^2
  field_simp [hd,hdc,hl,h.N_ne,h.v_ne,ThirdSourceTensorSavedTopIndexRatio811.color4_ne v N Z hp]
  dsimp [numerator18,denominator18,numerator6,denominator6,ThirdSourceTensorSavedTopLiteral811.xs,
    ThirdSourceTensorR11C5Arithmetic811.left_numerator1,ThirdSourceTensorR11C5Arithmetic811.left_denominator1,
    ThirdSourceTensorR11C5Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem coefficient_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) (hs : v^2*N^2-Z ≠ 0) :
    coefficient18 v N Z=-v^4*(b1 v N Z/B v N Z)*ThirdSourceTensorR11C5Actual811.coefficient 1 v N 1 Z+v^4*ThirdSourceTensorR2C5Actual811.coefficient 2 v N 1 Z := by
  rw [literal_binding v N Z h hp,ThirdSourceTensorSavedTopScaled811.C06.coefficient_binding v N Z h hp,ThirdSourceTensorSavedTopIndexRatio811.b1_over_B v N Z h hp hs]
  field_simp [h.N_ne,h.v_ne,ThirdSourceTensorSavedTopIndexRatio811.color4_ne v N Z hp] <;> ring
#print axioms coefficient_binding
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C18
