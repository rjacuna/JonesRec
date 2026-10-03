import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F3
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data PhysicalSecondPrimitiveData811
theorem denominator_binding7 (v N Y Z : K) :
    coefficientDenominator7 v N Y Z=coefficientDenominatorProduct7 v N Y Z := by
  simp [coefficientDenominator7,coefficientDenominatorProduct7,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne7 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator7 v N Y Z ≠ 0 := by
  rw [denominator_binding7]
  unfold coefficientDenominatorProduct7
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_binding8 (v N Y Z : K) :
    coefficientDenominator8 v N Y Z=coefficientDenominatorProduct8 v N Y Z := by
  simp [coefficientDenominator8,coefficientDenominatorProduct8,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne8 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator8 v N Y Z ≠ 0 := by
  rw [denominator_binding8]
  unfold coefficientDenominatorProduct8
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 6 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_binding9 (v N Y Z : K) :
    coefficientDenominator9 v N Y Z=coefficientDenominatorProduct9 v N Y Z := by
  simp [coefficientDenominator9,coefficientDenominatorProduct9,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne9 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator9 v N Y Z ≠ 0 := by
  rw [denominator_binding9]
  unfold coefficientDenominatorProduct9
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator3 v N Y Z≠0 :=
  denominator_ne9 v N Y Z h
theorem common_product0 (v N Y Z : K) :
    coefficientDenominator7 v N Y Z*multiplier3_0 v N Y Z=commonDenominator3 v N Y Z := by
  simp only [coefficientDenominator7,coefficientDenominator9,multiplier3_0,commonDenominator3] <;> ring
theorem common_product1 (v N Y Z : K) :
    coefficientDenominator8 v N Y Z*multiplier3_1 v N Y Z=commonDenominator3 v N Y Z := by
  simp only [coefficientDenominator8,coefficientDenominator9,multiplier3_1,commonDenominator3] <;> ring
theorem common_product2 (v N Y Z : K) :
    coefficientDenominator9 v N Y Z*multiplier3_2 v N Y Z=commonDenominator3 v N Y Z := by
  simp only [coefficientDenominator9,multiplier3_2,commonDenominator3] <;> ring
theorem quotient_denominator_binding (v N Y Z : K) :
    quotientDenominator3 v N Y Z=(-1 : K)*commonDenominator3 v N Y Z*Y := by
  simp only [quotientDenominator3,quotientDenominator3part0,quotientDenominator3part1,coefficientDenominator9,commonDenominator3] <;> ring
theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator3 v N Y Z≠0 := by
  rw [quotient_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)
theorem numerator_binding (v N Y Z : K) :
    jointNumerator3 v N Y Z=(Y-v^2*N^2)*(-1 : K)*quotientNumerator3 v N Y Z := by
  simp only [jointNumerator3,quotientNumerator3,quotientNumerator3part0,quotientNumerator3part1,quotientNumerator3part2,quotientNumerator3part3,coefficientNumerator7,coefficientNumerator8,coefficientNumerator9,multiplier3_0,multiplier3_1,multiplier3_2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive3 v N Y Z=jointNumerator3 v N Y Z/(commonDenominator3 v N Y Z*Y) := by
  have e0 := FirstFluxCommonDenominator.fraction (coefficientNumerator7 v N Y Z) (coefficientDenominator7 v N Y Z) (multiplier3_0 v N Y Z) (commonDenominator3 v N Y Z) (denominator_ne7 v N Y Z h) (common_ne v N Y Z h) (common_product0 v N Y Z)
  have e1 := FirstFluxCommonDenominator.fraction (coefficientNumerator8 v N Y Z) (coefficientDenominator8 v N Y Z) (multiplier3_1 v N Y Z) (commonDenominator3 v N Y Z) (denominator_ne8 v N Y Z h) (common_ne v N Y Z h) (common_product1 v N Y Z)
  have e2 := FirstFluxCommonDenominator.fraction (coefficientNumerator9 v N Y Z) (coefficientDenominator9 v N Y Z) (multiplier3_2 v N Y Z) (commonDenominator3 v N Y Z) (denominator_ne9 v N Y Z h) (common_ne v N Y Z h) (common_product2 v N Y Z)
  simp only [originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]
  simp only [originalCoefficient7,originalCoefficient8,originalCoefficient9]
  rw [e0,e1,e2]
  simp only [jointNumerator3,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive3 v N Y Z=(Y-v^2*N^2)*quotientValue3 v N Y Z := by
  rw [nested_common v N Y Z h,numerator_binding,quotientValue3,quotient_denominator_binding]
  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring
theorem future_cross (v N Z : K) :
    quotientNumerator3 v N (v^2*N^2) Z*futureDenominator3 v N 1 Z=futureNumerator3 v N 1 Z*quotientDenominator3 v N (v^2*N^2) Z := by
  simp only [futureNumerator3,futureNumerator3part0,futureDenominator3,futureDenominator3part0,quotientNumerator3,quotientNumerator3part0,quotientNumerator3part1,quotientNumerator3part2,quotientNumerator3part3,coefficientNumerator7,coefficientNumerator8,coefficientNumerator9,quotientDenominator3,quotientDenominator3part0,quotientDenominator3part1] <;> ring
theorem future_denominator_binding (v N Z : K) : futureDenominator3 v N 1 Z=(-1 : K)*(atom v N 1 Z 1)^8*(atom v N 1 Z 2)^8*(atom v N 1 Z 3)^2*(atom v N 1 Z 4)^2*(atom v N 1 Z 5)^1 := by
  simp [futureDenominator3,futureDenominator3part0,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator3 v N 1 Z≠0 := by
  rw [future_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 8 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 1))) (pow_ne_zero 8 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 2))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 3))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 4))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 5))
theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :
    quotientValue3 v N (v^2*N^2) Z=futureValue3 v N 1 Z := by
  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)
#print axioms quotient_binding
#print axioms future_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F3
