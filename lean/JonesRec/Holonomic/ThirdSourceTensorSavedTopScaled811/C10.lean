import JonesRec.Holonomic.ThirdSourceGuard811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopLiteral811
import JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C10
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem denominator_factor (v N Z : K) : denominator10 v N Z=(-1 : K)*(2*Z - 1)*(N)^2*(v)^6*(-N^2 + Z)*(v^2*Z - 1)^2 := by
  dsimp [denominator10,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem source_denominator (v N Z : K) :
    ThirdSourceTensorR2C4Arithmetic811.left_denominator1 v N 1 Z = (v^2)*denominator10 v N Z := by
  dsimp [ThirdSourceTensorR2C4Arithmetic811.left_denominator1,ThirdSourceTensorR2C4Arithmetic811.xs,Recon.PolynomialCircuit.eval,denominator10,ThirdSourceTensorSavedTopLiteral811.xs]
  ring
theorem coefficient_binding (v N Z : K) (h : Regular v N 1 Z)
    (hp : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient10 v N Z = (-v^2)*ThirdSourceTensorR2C4Actual811.coefficient 1 v N 1 Z := by
  have hd : denominator10 v N Z ≠ 0 := by
    have hi : -N^2+Z ≠ 0 := by
      intro hz
      apply h.interior
      linear_combination -hz
    rw [denominator_factor]
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne | exact h.N_ne | exact h.self | exact hp.frame | exact hp.colorPlus | exact hp.colorMinus | exact hp.color2Plus | exact hp.color2Minus | exact hp.oddPlus | exact hp.oddMinus | exact hi | solve | norm_num
  change numerator10 v N Z/denominator10 v N Z =
    (-v^2)*(ThirdSourceTensorR2C4Arithmetic811.left_numerator1 v N 1 Z / ThirdSourceTensorR2C4Arithmetic811.left_denominator1 v N 1 Z)
  rw [source_denominator]
  field_simp [hd,h.N_ne,h.v_ne]
  dsimp [numerator10,ThirdSourceTensorSavedTopLiteral811.xs,ThirdSourceTensorR2C4Arithmetic811.left_numerator1,ThirdSourceTensorR2C4Arithmetic811.xs,Recon.PolynomialCircuit.eval]
  ring
#print axioms coefficient_binding
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C10
