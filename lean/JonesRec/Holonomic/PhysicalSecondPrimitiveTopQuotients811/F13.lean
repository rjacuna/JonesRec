import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F13
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data PhysicalSecondPrimitiveData811
theorem denominator_binding31 (v N Y Z : K) :
    coefficientDenominator31 v N Y Z=coefficientDenominatorProduct31 v N Y Z := by
  simp [coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2,coefficientDenominatorProduct31,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne31 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator31 v N Y Z ≠ 0 := by
  rw [denominator_binding31]
  unfold coefficientDenominatorProduct31
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_binding32 (v N Y Z : K) :
    coefficientDenominator32 v N Y Z=coefficientDenominatorProduct32 v N Y Z := by
  simp [coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2,coefficientDenominatorProduct32,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne32 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator32 v N Y Z ≠ 0 := by
  rw [denominator_binding32]
  unfold coefficientDenominatorProduct32
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 1 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_binding33 (v N Y Z : K) :
    coefficientDenominator33 v N Y Z=coefficientDenominatorProduct33 v N Y Z := by
  simp [coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,coefficientDenominatorProduct33,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne33 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator33 v N Y Z ≠ 0 := by
  rw [denominator_binding33]
  unfold coefficientDenominatorProduct33
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 3 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator13 v N Y Z≠0 :=
  denominator_ne33 v N Y Z h
theorem common_product0 (v N Y Z : K) :
    coefficientDenominator31 v N Y Z*multiplier13_0 v N Y Z=commonDenominator13 v N Y Z := by
  simp only [coefficientDenominator31,coefficientDenominator33,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,multiplier13_0,commonDenominator13] <;> ring
theorem common_product1 (v N Y Z : K) :
    coefficientDenominator32 v N Y Z*multiplier13_1 v N Y Z=commonDenominator13 v N Y Z := by
  simp only [coefficientDenominator32,coefficientDenominator33,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,multiplier13_1,commonDenominator13] <;> ring
theorem common_product2 (v N Y Z : K) :
    coefficientDenominator33 v N Y Z*multiplier13_2 v N Y Z=commonDenominator13 v N Y Z := by
  simp only [coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,multiplier13_2,commonDenominator13] <;> ring
theorem quotient_denominator_binding (v N Y Z : K) :
    quotientDenominator13 v N Y Z=(-1 : K)*commonDenominator13 v N Y Z*Y := by
  simp only [quotientDenominator13,quotientDenominator13part0,quotientDenominator13part1,quotientDenominator13part2,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,commonDenominator13] <;> ring
theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator13 v N Y Z≠0 := by
  rw [quotient_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)
theorem numerator_binding (v N Y Z : K) :
    jointNumerator13 v N Y Z=(Y-v^2*N^2)*(-1 : K)*quotientNumerator13 v N Y Z := by
  simp only [jointNumerator13,quotientNumerator13,quotientNumerator13part0,quotientNumerator13part1,quotientNumerator13part2,quotientNumerator13part3,quotientNumerator13part4,quotientNumerator13part5,quotientNumerator13part6,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,multiplier13_0,multiplier13_1,multiplier13_2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive13 v N Y Z=jointNumerator13 v N Y Z/(commonDenominator13 v N Y Z*Y) := by
  have e0 := FirstFluxCommonDenominator.fraction (coefficientNumerator31 v N Y Z) (coefficientDenominator31 v N Y Z) (multiplier13_0 v N Y Z) (commonDenominator13 v N Y Z) (denominator_ne31 v N Y Z h) (common_ne v N Y Z h) (common_product0 v N Y Z)
  have e1 := FirstFluxCommonDenominator.fraction (coefficientNumerator32 v N Y Z) (coefficientDenominator32 v N Y Z) (multiplier13_1 v N Y Z) (commonDenominator13 v N Y Z) (denominator_ne32 v N Y Z h) (common_ne v N Y Z h) (common_product1 v N Y Z)
  have e2 := FirstFluxCommonDenominator.fraction (coefficientNumerator33 v N Y Z) (coefficientDenominator33 v N Y Z) (multiplier13_2 v N Y Z) (commonDenominator13 v N Y Z) (denominator_ne33 v N Y Z h) (common_ne v N Y Z h) (common_product2 v N Y Z)
  simp only [originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]
  simp only [originalCoefficient31,originalCoefficient32,originalCoefficient33]
  rw [e0,e1,e2]
  simp only [jointNumerator13,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive13 v N Y Z=(Y-v^2*N^2)*quotientValue13 v N Y Z := by
  rw [nested_common v N Y Z h,numerator_binding,quotientValue13,quotient_denominator_binding]
  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring
theorem future_cross (v N Z : K) :
    quotientNumerator13 v N (v^2*N^2) Z*futureDenominator13 v N 1 Z=futureNumerator13 v N 1 Z*quotientDenominator13 v N (v^2*N^2) Z := by
  simp only [futureNumerator13,futureNumerator13part0,futureDenominator13,futureDenominator13part0,quotientNumerator13,quotientNumerator13part0,quotientNumerator13part1,quotientNumerator13part2,quotientNumerator13part3,quotientNumerator13part4,quotientNumerator13part5,quotientNumerator13part6,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,quotientDenominator13,quotientDenominator13part0,quotientDenominator13part1,quotientDenominator13part2] <;> ring
theorem future_denominator_binding (v N Z : K) : futureDenominator13 v N 1 Z=(-1 : K)*(atom v N 1 Z 1)^4*(atom v N 1 Z 2)^3*(atom v N 1 Z 3)^2*(atom v N 1 Z 4)^2*(atom v N 1 Z 5)^1*(atom v N 1 Z 9)^1*(atom v N 1 Z 10)^1 := by
  simp [futureDenominator13,futureDenominator13part0,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator13 v N 1 Z≠0 := by
  rw [future_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 4 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 1))) (pow_ne_zero 3 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 2))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 3))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 4))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 5))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 9))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 10))
theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :
    quotientValue13 v N (v^2*N^2) Z=futureValue13 v N 1 Z := by
  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)
#print axioms quotient_binding
#print axioms future_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F13
