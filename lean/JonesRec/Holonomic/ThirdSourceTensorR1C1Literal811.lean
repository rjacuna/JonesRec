import JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811
namespace JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811
noncomputable section
variable {K : Type*} [Field K]
def literal_selectedCoefficient6 (v N Z : K) : K := (v^4*N^4 + (-2)*v^2*N^2*Z + Z^2)/(v^12*N^8*Z^2 + (-1)*v^12*N^6*Z^3 + (-2)*v^10*N^8*Z + v^10*N^6*Z^2 + v^10*N^4*Z^3 + v^8*N^8 + v^8*N^6*Z + (-2)*v^8*N^4*Z^2 + (-1)*v^6*N^6 + v^6*N^4*Z)
theorem literal_selectedCoefficient6_binding (v N Z : K) : literal_selectedCoefficient6 v N Z = selectedCoefficient6 v N Z := by
  unfold literal_selectedCoefficient6 selectedCoefficient6
  congr 1 <;> ring
#print axioms literal_selectedCoefficient6_binding
def literal_selectedCoefficient28 (v N Z : K) : K := ((-1)*v^8*N^6 + (2)*v^6*N^4*Z + v^4*N^4 + (-1)*v^4*N^2*Z^2 + (-2)*v^2*N^2*Z + Z^2)/(v^16*N^10*Z^2 + (-1)*v^16*N^8*Z^3 + (-2)*v^14*N^10*Z + v^14*N^8*Z^2 + v^14*N^6*Z^3 + v^12*N^10 + v^12*N^8*Z + (-2)*v^12*N^6*Z^2 + (-1)*v^10*N^8 + (-1)*v^10*N^6*Z^2 + v^10*N^6*Z + v^10*N^4*Z^3 + (2)*v^8*N^6*Z + (-1)*v^8*N^4*Z^2 + (-1)*v^8*N^2*Z^3 + (-1)*v^6*N^6 + (-1)*v^6*N^4*Z + (2)*v^6*N^2*Z^2 + v^4*N^4 + (-1)*v^4*N^2*Z)
theorem literal_selectedCoefficient28_binding (v N Z : K) : literal_selectedCoefficient28 v N Z = selectedCoefficient28 v N Z := by
  unfold literal_selectedCoefficient28 selectedCoefficient28
  congr 1 <;> ring
#print axioms literal_selectedCoefficient28_binding
def literal_zeroCoefficient2 (v N Z : K) : K := (v^2*N^2*Z + (-1)*Z^2)/(v^4*N^2*Z^2 + (-1)*v^4*Z^3 + (-2)*v^2*N^2*Z + (2)*v^2*Z^2 + N^2 + (-1)*Z)
theorem literal_zeroCoefficient2_binding (v N Z : K) : literal_zeroCoefficient2 v N Z = zeroCoefficient2 v N Z := by
  unfold literal_zeroCoefficient2 zeroCoefficient2
  congr 1 <;> ring
#print axioms literal_zeroCoefficient2_binding
theorem original_coefficient1_1 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor1 : v^2*N^2-1 ≠ 0) :
    literal_selectedCoefficient6 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 6 1 +
      literal_selectedCoefficient28 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 28 1 +
      literal_zeroCoefficient2 v N Z * ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 2 1 = 0 := by
  rw [literal_selectedCoefficient6_binding,literal_selectedCoefficient28_binding,literal_zeroCoefficient2_binding]
  exact actual_coefficient1_1 v N Y Z hOuter hMoment hY hColor1
#print axioms original_coefficient1_1
end
end JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811
