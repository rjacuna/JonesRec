import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F5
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
theorem denominator_binding13 (v N Y Z : K) :
    coefficientDenominator13 v N Y Z=coefficientDenominatorProduct13 v N Y Z := by
  simp [coefficientDenominator13,coefficientDenominatorProduct13,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne13 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator13 v N Y Z ≠ 0 := by
  rw [denominator_binding13]
  unfold coefficientDenominatorProduct13
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem denominator_binding14 (v N Y Z : K) :
    coefficientDenominator14 v N Y Z=coefficientDenominatorProduct14 v N Y Z := by
  simp [coefficientDenominator14,coefficientDenominatorProduct14,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne14 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator14 v N Y Z ≠ 0 := by
  rw [denominator_binding14]
  unfold coefficientDenominatorProduct14
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator5 v N Y Z≠0 :=
  denominator_ne14 v N Y Z h
theorem common_product0 (v N Y Z : K) :
    coefficientDenominator12 v N Y Z*multiplier5_0 v N Y Z=commonDenominator5 v N Y Z := by
  simp only [coefficientDenominator12,coefficientDenominator14,multiplier5_0,commonDenominator5] <;> ring
theorem common_product1 (v N Y Z : K) :
    coefficientDenominator13 v N Y Z*multiplier5_1 v N Y Z=commonDenominator5 v N Y Z := by
  simp only [coefficientDenominator13,coefficientDenominator14,multiplier5_1,commonDenominator5] <;> ring
theorem common_product2 (v N Y Z : K) :
    coefficientDenominator14 v N Y Z*multiplier5_2 v N Y Z=commonDenominator5 v N Y Z := by
  simp only [coefficientDenominator14,multiplier5_2,commonDenominator5] <;> ring
theorem quotient_denominator_binding (v N Y Z : K) :
    quotientDenominator5 v N Y Z=(-1 : K)*commonDenominator5 v N Y Z*Y := by
  simp only [quotientDenominator5,quotientDenominator5part0,quotientDenominator5part1,coefficientDenominator14,commonDenominator5] <;> ring
theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator5 v N Y Z≠0 := by
  rw [quotient_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)
theorem numerator_binding (v N Y Z : K) :
    jointNumerator5 v N Y Z=(Y-v^2*N^2)*(-1 : K)*quotientNumerator5 v N Y Z := by
  simp only [jointNumerator5,quotientNumerator5,quotientNumerator5part0,quotientNumerator5part1,quotientNumerator5part2,quotientNumerator5part3,coefficientNumerator12,coefficientNumerator13,coefficientNumerator14,multiplier5_0,multiplier5_1,multiplier5_2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive5 v N Y Z=jointNumerator5 v N Y Z/(commonDenominator5 v N Y Z*Y) := by
  have e0 := FirstFluxCommonDenominator.fraction (coefficientNumerator12 v N Y Z) (coefficientDenominator12 v N Y Z) (multiplier5_0 v N Y Z) (commonDenominator5 v N Y Z) (denominator_ne12 v N Y Z h) (common_ne v N Y Z h) (common_product0 v N Y Z)
  have e1 := FirstFluxCommonDenominator.fraction (coefficientNumerator13 v N Y Z) (coefficientDenominator13 v N Y Z) (multiplier5_1 v N Y Z) (commonDenominator5 v N Y Z) (denominator_ne13 v N Y Z h) (common_ne v N Y Z h) (common_product1 v N Y Z)
  have e2 := FirstFluxCommonDenominator.fraction (coefficientNumerator14 v N Y Z) (coefficientDenominator14 v N Y Z) (multiplier5_2 v N Y Z) (commonDenominator5 v N Y Z) (denominator_ne14 v N Y Z h) (common_ne v N Y Z h) (common_product2 v N Y Z)
  simp only [originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]
  simp only [originalCoefficient12,originalCoefficient13,originalCoefficient14]
  rw [e0,e1,e2]
  simp only [jointNumerator5,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive5 v N Y Z=(Y-v^2*N^2)*quotientValue5 v N Y Z := by
  rw [nested_common v N Y Z h,numerator_binding,quotientValue5,quotient_denominator_binding]
  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring
theorem future_cross (v N Z : K) :
    quotientNumerator5 v N (v^2*N^2) Z*futureDenominator5 v N 1 Z=futureNumerator5 v N 1 Z*quotientDenominator5 v N (v^2*N^2) Z := by
  simp only [futureNumerator5,futureNumerator5part0,futureDenominator5,futureDenominator5part0,quotientNumerator5,quotientNumerator5part0,quotientNumerator5part1,quotientNumerator5part2,quotientNumerator5part3,coefficientNumerator12,coefficientNumerator13,coefficientNumerator14,quotientDenominator5,quotientDenominator5part0,quotientDenominator5part1] <;> ring
theorem future_denominator_binding (v N Z : K) : futureDenominator5 v N 1 Z=(-1 : K)*(atom v N 1 Z 1)^10*(atom v N 1 Z 2)^12*(atom v N 1 Z 3)^2*(atom v N 1 Z 4)^2*(atom v N 1 Z 5)^1 := by
  simp [futureDenominator5,futureDenominator5part0,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator5 v N 1 Z≠0 := by
  rw [future_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 10 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 1))) (pow_ne_zero 12 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 2))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 3))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 4))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 5))
theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :
    quotientValue5 v N (v^2*N^2) Z=futureValue5 v N 1 Z := by
  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)
#print axioms quotient_binding
#print axioms future_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F5
