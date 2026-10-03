import JonesRec.Holonomic.ThirdSourceTensorConstantEven811
namespace JonesRec.Holonomic.ThirdSourceTensorConstantEvenLiteral811
open ThirdSourceTensorConstantEven811 ThirdSourceTensorR1C1Actual811
noncomputable section
variable {K : Type*} [Field K]
def literal_coefficientConstant (v N Z : K) : K := (v^2*N^2*Z + (-1)*Z^2)/(v^6*N^4*Z^2 + (-1)*v^6*N^2*Z^3 + (-2)*v^4*N^4*Z + (2)*v^4*N^2*Z^2 + v^2*N^4 + (-1)*v^2*N^2*Z)
theorem literal_coefficientConstant_binding (v N Z : K) : literal_coefficientConstant v N Z = coefficientConstant v N Z := by
  unfold literal_coefficientConstant coefficientConstant zeroCoefficient2
  try rw [div_div]
  congr 1 <;> ring
def literal_selectedCoefficient6 (v N Z : K) : K := (v^4*N^4 + (-2)*v^2*N^2*Z + Z^2)/(v^12*N^8*Z^2 + (-1)*v^12*N^6*Z^3 + (-2)*v^10*N^8*Z + v^10*N^6*Z^2 + v^10*N^4*Z^3 + v^8*N^8 + v^8*N^6*Z + (-2)*v^8*N^4*Z^2 + (-1)*v^6*N^6 + v^6*N^4*Z)
theorem literal_selectedCoefficient6_binding (v N Z : K) : literal_selectedCoefficient6 v N Z = selectedCoefficient6 v N Z := by
  unfold literal_selectedCoefficient6 selectedCoefficient6
  try rw [div_div]
  congr 1 <;> ring
def literal_coefficientSelf (v N Z : K) : K := (v^2*N^2*Z + (-1)*v^2*N^2 + (-1)*Z^2 + Z)/(v^8*N^4*Z^2 + (-1)*v^8*N^2*Z^3 + (-2)*v^6*N^4*Z + v^6*N^2*Z^2 + v^6*Z^3 + v^4*N^4 + v^4*N^2*Z + (-2)*v^4*Z^2 + (-1)*v^2*N^2 + v^2*Z)
theorem literal_coefficientSelf_binding (v N Z : K) : literal_coefficientSelf v N Z = coefficientSelf v N Z := by
  unfold literal_coefficientSelf coefficientSelf
  try rw [div_div]
  congr 1 <;> ring
def literal_zeroCoefficient2 (v N Z : K) : K := (v^2*N^2*Z + (-1)*Z^2)/(v^4*N^2*Z^2 + (-1)*v^4*Z^3 + (-2)*v^2*N^2*Z + (2)*v^2*Z^2 + N^2 + (-1)*Z)
theorem literal_zeroCoefficient2_binding (v N Z : K) : literal_zeroCoefficient2 v N Z = zeroCoefficient2 v N Z := by
  unfold literal_zeroCoefficient2 zeroCoefficient2
  try rw [div_div]
  congr 1 <;> ring
def zeroRow : Fin 3 → Fin 22 := ![2,10,12]
def targetColumn : Fin 3 → Fin 22 := ![0,8,8]
def selectedRow0 : Fin 3 → Fin 65 := ![0,2,2]
def selectedRow1 : Fin 3 → Fin 65 := ![5,13,13]
def selectedRow2 : Fin 3 → Fin 65 := ![27,33,33]
theorem original_family_balance (family : Fin 3) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y)
    (hColor1 : v^2*N^2-1 ≠ 0) :
    literal_coefficientConstant v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow0 family) (targetColumn family) +
      literal_selectedCoefficient6 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow1 family) (targetColumn family) +
      literal_coefficientSelf v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow2 family) (targetColumn family) +
      literal_zeroCoefficient2 v N Z * ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z (zeroRow family) (targetColumn family) = 0 := by
  rw [literal_coefficientConstant_binding,literal_selectedCoefficient6_binding,literal_coefficientSelf_binding,literal_zeroCoefficient2_binding]
  fin_cases family <;> exact actual_coefficient1_0 v N Y Z hOuter hMoment hColor1
#print axioms original_family_balance
end
end JonesRec.Holonomic.ThirdSourceTensorConstantEvenLiteral811
