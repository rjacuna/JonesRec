import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F10
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data PhysicalSecondPrimitiveData811
theorem denominator_binding12 (v N Y Z : K) :
    coefficientDenominator12 v N Y Z=coefficientDenominatorProduct12 v N Y Z := by
  simp [coefficientDenominator12,coefficientDenominatorProduct12,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne12 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator12 v N Y Z ≠ 0 := by
  rw [denominator_binding12]
  unfold coefficientDenominatorProduct12
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem denominator_binding24 (v N Y Z : K) :
    coefficientDenominator24 v N Y Z=coefficientDenominatorProduct24 v N Y Z := by
  simp [coefficientDenominator24,coefficientDenominatorProduct24,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne24 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator24 v N Y Z ≠ 0 := by
  rw [denominator_binding24]
  unfold coefficientDenominatorProduct24
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem denominator_binding25 (v N Y Z : K) :
    coefficientDenominator25 v N Y Z=coefficientDenominatorProduct25 v N Y Z := by
  simp [coefficientDenominator25,coefficientDenominatorProduct25,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne25 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator25 v N Y Z ≠ 0 := by
  rw [denominator_binding25]
  unfold coefficientDenominatorProduct25
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator10 v N Y Z≠0 :=
  denominator_ne25 v N Y Z h
theorem common_product0 (v N Y Z : K) :
    coefficientDenominator12 v N Y Z*multiplier10_0 v N Y Z=commonDenominator10 v N Y Z := by
  simp only [coefficientDenominator12,coefficientDenominator25,multiplier10_0,commonDenominator10] <;> ring
theorem common_product1 (v N Y Z : K) :
    coefficientDenominator24 v N Y Z*multiplier10_1 v N Y Z=commonDenominator10 v N Y Z := by
  simp only [coefficientDenominator24,coefficientDenominator25,multiplier10_1,commonDenominator10] <;> ring
theorem common_product2 (v N Y Z : K) :
    coefficientDenominator25 v N Y Z*multiplier10_2 v N Y Z=commonDenominator10 v N Y Z := by
  simp only [coefficientDenominator25,multiplier10_2,commonDenominator10] <;> ring
theorem quotient_denominator_binding (v N Y Z : K) :
    quotientDenominator10 v N Y Z=(1 : K)*commonDenominator10 v N Y Z*Y := by
  simp only [quotientDenominator10,quotientDenominator10part0,quotientDenominator10part1,coefficientDenominator25,commonDenominator10] <;> ring
theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator10 v N Y Z≠0 := by
  rw [quotient_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)
theorem numerator_binding (v N Y Z : K) :
    jointNumerator10 v N Y Z=(Y-v^2*N^2)*(1 : K)*quotientNumerator10 v N Y Z := by
  simp only [jointNumerator10,quotientNumerator10,quotientNumerator10part0,quotientNumerator10part1,quotientNumerator10part2,quotientNumerator10part3,coefficientNumerator12,coefficientNumerator24,coefficientNumerator25,multiplier10_0,multiplier10_1,multiplier10_2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive10 v N Y Z=jointNumerator10 v N Y Z/(commonDenominator10 v N Y Z*Y) := by
  have e0 := FirstFluxCommonDenominator.fraction (coefficientNumerator12 v N Y Z) (coefficientDenominator12 v N Y Z) (multiplier10_0 v N Y Z) (commonDenominator10 v N Y Z) (denominator_ne12 v N Y Z h) (common_ne v N Y Z h) (common_product0 v N Y Z)
  have e1 := FirstFluxCommonDenominator.fraction (coefficientNumerator24 v N Y Z) (coefficientDenominator24 v N Y Z) (multiplier10_1 v N Y Z) (commonDenominator10 v N Y Z) (denominator_ne24 v N Y Z h) (common_ne v N Y Z h) (common_product1 v N Y Z)
  have e2 := FirstFluxCommonDenominator.fraction (coefficientNumerator25 v N Y Z) (coefficientDenominator25 v N Y Z) (multiplier10_2 v N Y Z) (commonDenominator10 v N Y Z) (denominator_ne25 v N Y Z h) (common_ne v N Y Z h) (common_product2 v N Y Z)
  simp only [originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]
  simp only [originalCoefficient12,originalCoefficient24,originalCoefficient25]
  rw [e0,e1,e2]
  simp only [jointNumerator10,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive10 v N Y Z=(Y-v^2*N^2)*quotientValue10 v N Y Z := by
  rw [nested_common v N Y Z h,numerator_binding,quotientValue10,quotient_denominator_binding]
  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring
theorem future_cross (v N Z : K) :
    quotientNumerator10 v N (v^2*N^2) Z*futureDenominator10 v N 1 Z=futureNumerator10 v N 1 Z*quotientDenominator10 v N (v^2*N^2) Z := by
  simp only [futureNumerator10,futureNumerator10part0,futureDenominator10,futureDenominator10part0,quotientNumerator10,quotientNumerator10part0,quotientNumerator10part1,quotientNumerator10part2,quotientNumerator10part3,coefficientNumerator12,coefficientNumerator24,coefficientNumerator25,quotientDenominator10,quotientDenominator10part0,quotientDenominator10part1] <;> ring
theorem future_denominator_binding (v N Z : K) : futureDenominator10 v N 1 Z=(-1 : K)*(atom v N 1 Z 1)^10*(atom v N 1 Z 2)^12*(atom v N 1 Z 3)^2*(atom v N 1 Z 4)^2*(atom v N 1 Z 5)^1 := by
  simp [futureDenominator10,futureDenominator10part0,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator10 v N 1 Z≠0 := by
  rw [future_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 10 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 1))) (pow_ne_zero 12 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 2))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 3))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 4))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 5))
theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :
    quotientValue10 v N (v^2*N^2) Z=futureValue10 v N 1 Z := by
  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)
#print axioms quotient_binding
#print axioms future_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F10
