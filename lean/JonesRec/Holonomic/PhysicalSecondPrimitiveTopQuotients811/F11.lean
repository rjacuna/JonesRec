import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F11
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data PhysicalSecondPrimitiveData811
theorem denominator_binding26 (v N Y Z : K) :
    coefficientDenominator26 v N Y Z=coefficientDenominatorProduct26 v N Y Z := by
  simp [coefficientDenominator26,coefficientDenominatorProduct26,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne26 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator26 v N Y Z ≠ 0 := by
  rw [denominator_binding26]
  unfold coefficientDenominatorProduct26
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_binding27 (v N Y Z : K) :
    coefficientDenominator27 v N Y Z=coefficientDenominatorProduct27 v N Y Z := by
  simp [coefficientDenominator27,coefficientDenominatorProduct27,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne27 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator27 v N Y Z ≠ 0 := by
  rw [denominator_binding27]
  unfold coefficientDenominatorProduct27
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_binding28 (v N Y Z : K) :
    coefficientDenominator28 v N Y Z=coefficientDenominatorProduct28 v N Y Z := by
  simp [coefficientDenominator28,coefficientDenominatorProduct28,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne28 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator28 v N Y Z ≠ 0 := by
  rw [denominator_binding28]
  unfold coefficientDenominatorProduct28
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator11 v N Y Z≠0 :=
  denominator_ne28 v N Y Z h
theorem common_product0 (v N Y Z : K) :
    coefficientDenominator26 v N Y Z*multiplier11_0 v N Y Z=commonDenominator11 v N Y Z := by
  simp only [coefficientDenominator26,coefficientDenominator28,multiplier11_0,commonDenominator11] <;> ring
theorem common_product1 (v N Y Z : K) :
    coefficientDenominator27 v N Y Z*multiplier11_1 v N Y Z=commonDenominator11 v N Y Z := by
  simp only [coefficientDenominator27,coefficientDenominator28,multiplier11_1,commonDenominator11] <;> ring
theorem common_product2 (v N Y Z : K) :
    coefficientDenominator28 v N Y Z*multiplier11_2 v N Y Z=commonDenominator11 v N Y Z := by
  simp only [coefficientDenominator28,multiplier11_2,commonDenominator11] <;> ring
theorem quotient_denominator_binding (v N Y Z : K) :
    quotientDenominator11 v N Y Z=(-1 : K)*commonDenominator11 v N Y Z*Y := by
  simp only [quotientDenominator11,quotientDenominator11part0,coefficientDenominator28,commonDenominator11] <;> ring
theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator11 v N Y Z≠0 := by
  rw [quotient_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)
theorem numerator_binding (v N Y Z : K) :
    jointNumerator11 v N Y Z=(Y-v^2*N^2)*(-1 : K)*quotientNumerator11 v N Y Z := by
  simp only [jointNumerator11,quotientNumerator11,quotientNumerator11part0,coefficientNumerator26,coefficientNumerator27,coefficientNumerator28,multiplier11_0,multiplier11_1,multiplier11_2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive11 v N Y Z=jointNumerator11 v N Y Z/(commonDenominator11 v N Y Z*Y) := by
  have e0 := FirstFluxCommonDenominator.fraction (coefficientNumerator26 v N Y Z) (coefficientDenominator26 v N Y Z) (multiplier11_0 v N Y Z) (commonDenominator11 v N Y Z) (denominator_ne26 v N Y Z h) (common_ne v N Y Z h) (common_product0 v N Y Z)
  have e1 := FirstFluxCommonDenominator.fraction (coefficientNumerator27 v N Y Z) (coefficientDenominator27 v N Y Z) (multiplier11_1 v N Y Z) (commonDenominator11 v N Y Z) (denominator_ne27 v N Y Z h) (common_ne v N Y Z h) (common_product1 v N Y Z)
  have e2 := FirstFluxCommonDenominator.fraction (coefficientNumerator28 v N Y Z) (coefficientDenominator28 v N Y Z) (multiplier11_2 v N Y Z) (commonDenominator11 v N Y Z) (denominator_ne28 v N Y Z h) (common_ne v N Y Z h) (common_product2 v N Y Z)
  simp only [originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]
  simp only [originalCoefficient26,originalCoefficient27,originalCoefficient28]
  rw [e0,e1,e2]
  simp only [jointNumerator11,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive11 v N Y Z=(Y-v^2*N^2)*quotientValue11 v N Y Z := by
  rw [nested_common v N Y Z h,numerator_binding,quotientValue11,quotient_denominator_binding]
  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring
theorem future_cross (v N Z : K) :
    quotientNumerator11 v N (v^2*N^2) Z*futureDenominator11 v N 1 Z=futureNumerator11 v N 1 Z*quotientDenominator11 v N (v^2*N^2) Z := by
  simp only [futureNumerator11,futureDenominator11,futureDenominator11part0,quotientNumerator11,quotientNumerator11part0,coefficientNumerator26,coefficientNumerator27,coefficientNumerator28,quotientDenominator11,quotientDenominator11part0] <;> ring
theorem future_denominator_binding (v N Z : K) : futureDenominator11 v N 1 Z=(1 : K) := by
  simp [futureDenominator11,futureDenominator11part0,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator11 v N 1 Z≠0 := by
  rw [future_denominator_binding]
  exact (by norm_num : (1 : K) ≠ 0)
theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :
    quotientValue11 v N (v^2*N^2) Z=futureValue11 v N 1 Z := by
  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)
#print axioms quotient_binding
#print axioms future_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F11
