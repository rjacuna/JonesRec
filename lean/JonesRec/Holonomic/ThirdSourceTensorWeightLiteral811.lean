import JonesRec.Holonomic.ThirdSourceTensorWeightPilot811
namespace JonesRec.Holonomic.ThirdSourceTensorWeightLiteral811
open ThirdSourceTensorWeightPilot811
noncomputable section
variable {K : Type*} [Field K]
def selectedNumerator (v N Z : K) : K := (v^8*N^6 + (-2)*v^6*N^4*Z + (-1)*v^4*N^4 + v^4*N^2*Z^2 + (2)*v^2*N^2*Z + (-1)*Z^2)
def selectedDenominator (v N Z : K) : K := (v^14*N^8*Z^2 + (-1)*v^14*N^6*Z^3 + (-2)*v^12*N^8*Z + (2)*v^12*N^6*Z^2 + v^10*N^8 + (-1)*v^10*N^6*Z + (-1)*v^8*N^4*Z^2 + v^8*N^2*Z^3 + (2)*v^6*N^4*Z + (-2)*v^6*N^2*Z^2 + (-1)*v^4*N^4 + v^4*N^2*Z)
def literalSelected (v N Z : K) : K := selectedNumerator v N Z/selectedDenominator v N Z
def zeroNumerator (v N Z : K) : K := (v^8*N^6 + (-2)*v^6*N^4*Z + v^4*N^2*Z^2)
def zeroDenominator (v N Z : K) : K := (v^14*N^8*Z^2 + (-1)*v^14*N^6*Z^3 + (-2)*v^12*N^8*Z + (2)*v^12*N^6*Z^2 + v^10*N^8 + (-1)*v^10*N^6*Z^2 + (-1)*v^10*N^6*Z + v^10*N^4*Z^3 + (2)*v^8*N^6*Z + (-3)*v^8*N^4*Z^2 + v^8*N^2*Z^3 + (-1)*v^6*N^6 + (3)*v^6*N^4*Z + (-2)*v^6*N^2*Z^2 + (-1)*v^4*N^4 + v^4*N^2*Z^2 + v^4*N^2*Z + (-1)*v^4*Z^3 + (-2)*v^2*N^2*Z + (2)*v^2*Z^2 + N^2 + (-1)*Z)
def literalZero (v N Z : K) : K := zeroNumerator v N Z/zeroDenominator v N Z
theorem literal_selected_binding (v N Z : K) : literalSelected v N Z = selectedCoefficient20_11 v N Z := by
  unfold literalSelected selectedNumerator selectedDenominator selectedCoefficient20_11 normalizedB0
  rw [div_mul_eq_mul_div,div_div]
  congr 1 <;> ring

theorem zero_denominator_factor (v N Z : K) : zeroDenominator v N Z =
    (v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1)*(v^4*N^2-1) := by
  unfold zeroDenominator
  ring

theorem literal_zero_binding (v N Z : K) (h : ThirdSourceIndex811.Regular v N 1 Z)
    (hColor2 : v^4*N^2-1 ≠ 0) : literalZero v N Z = zeroCoefficient20_11 v N Z := by
  have hd : zeroDenominator v N Z ≠ 0 := by
    rw [zero_denominator_factor]
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.self | exact h.interior | exact h.color3 | exact hColor2
  have hn : (v^2*N^2*(v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1))*(v^4*N^2-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne | exact h.N_ne | exact h.self | exact h.interior | exact h.color3 | exact hColor2
  unfold literalZero zeroCoefficient20_11 normalizedB0
  rw [div_mul_eq_mul_div,div_div]
  apply (div_eq_div_iff hd hn).2
  unfold zeroNumerator zeroDenominator
  ring

theorem original_coefficient20_11 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor2 : v^4*N^2-1 ≠ 0) :
    literalSelected v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 36 11 +
      literalZero v N Z * ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 11 11 =
        ThirdSourceTensorNodeAffine811.b0 v N Z := by
  rw [literal_selected_binding,literal_zero_binding v N Z hOuter hColor2]
  exact actual_coefficient20_11 v N Y Z hOuter hMoment hY hColor2

#print axioms literal_selected_binding
#print axioms literal_zero_binding
#print axioms original_coefficient20_11
end
end JonesRec.Holonomic.ThirdSourceTensorWeightLiteral811
