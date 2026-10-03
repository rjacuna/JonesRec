import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F9
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Data PhysicalSecondPrimitiveData811
theorem denominator_binding21 (v N Y Z : K) :
    coefficientDenominator21 v N Y Z=coefficientDenominatorProduct21 v N Y Z := by
  simp [coefficientDenominator21,coefficientDenominator21part0,coefficientDenominator21part1,coefficientDenominator21part2,coefficientDenominatorProduct21,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne21 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator21 v N Y Z ≠ 0 := by
  rw [denominator_binding21]
  unfold coefficientDenominatorProduct21
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_binding22 (v N Y Z : K) :
    coefficientDenominator22 v N Y Z=coefficientDenominatorProduct22 v N Y Z := by
  simp [coefficientDenominator22,coefficientDenominator22part0,coefficientDenominator22part1,coefficientDenominator22part2,coefficientDenominatorProduct22,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne22 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator22 v N Y Z ≠ 0 := by
  rw [denominator_binding22]
  unfold coefficientDenominatorProduct22
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 6 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_binding23 (v N Y Z : K) :
    coefficientDenominator23 v N Y Z=coefficientDenominatorProduct23 v N Y Z := by
  simp [coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,coefficientDenominatorProduct23,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem denominator_ne23 (v N Y Z : K) (h : Regular v N Y Z) :
    coefficientDenominator23 v N Y Z ≠ 0 := by
  rw [denominator_binding23]
  unfold coefficientDenominatorProduct23
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem common_ne (v N Y Z : K) (h : Regular v N Y Z) : commonDenominator9 v N Y Z≠0 :=
  denominator_ne23 v N Y Z h
theorem common_product0 (v N Y Z : K) :
    coefficientDenominator21 v N Y Z*multiplier9_0 v N Y Z=commonDenominator9 v N Y Z := by
  simp only [coefficientDenominator21,coefficientDenominator23,coefficientDenominator21part0,coefficientDenominator21part1,coefficientDenominator21part2,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,multiplier9_0,commonDenominator9] <;> ring
theorem common_product1 (v N Y Z : K) :
    coefficientDenominator22 v N Y Z*multiplier9_1 v N Y Z=commonDenominator9 v N Y Z := by
  simp only [coefficientDenominator22,coefficientDenominator23,coefficientDenominator22part0,coefficientDenominator22part1,coefficientDenominator22part2,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,multiplier9_1,commonDenominator9] <;> ring
theorem common_product2 (v N Y Z : K) :
    coefficientDenominator23 v N Y Z*multiplier9_2 v N Y Z=commonDenominator9 v N Y Z := by
  simp only [coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,multiplier9_2,commonDenominator9] <;> ring
theorem quotient_denominator_binding (v N Y Z : K) :
    quotientDenominator9 v N Y Z=(-1 : K)*commonDenominator9 v N Y Z*Y := by
  simp only [quotientDenominator9,quotientDenominator9part0,quotientDenominator9part1,quotientDenominator9part2,coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,commonDenominator9] <;> ring
theorem quotient_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : quotientDenominator9 v N Y Z≠0 := by
  rw [quotient_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (common_ne v N Y Z h)) (h.nonzero 0)
theorem numerator_binding (v N Y Z : K) :
    jointNumerator9 v N Y Z=(Y-v^2*N^2)*(-1 : K)*quotientNumerator9 v N Y Z := by
  simp only [jointNumerator9,quotientNumerator9,quotientNumerator9part0,quotientNumerator9part1,quotientNumerator9part2,quotientNumerator9part3,quotientNumerator9part4,quotientNumerator9part5,quotientNumerator9part6,coefficientNumerator21,coefficientNumerator21part0,coefficientNumerator21part1,coefficientNumerator21part2,coefficientNumerator21part3,coefficientNumerator22,coefficientNumerator22part0,coefficientNumerator22part1,coefficientNumerator22part2,coefficientNumerator22part3,coefficientNumerator23,coefficientNumerator23part0,coefficientNumerator23part1,coefficientNumerator23part2,coefficientNumerator23part3,multiplier9_0,multiplier9_1,multiplier9_2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive9 v N Y Z=jointNumerator9 v N Y Z/(commonDenominator9 v N Y Z*Y) := by
  have e0 := FirstFluxCommonDenominator.fraction (coefficientNumerator21 v N Y Z) (coefficientDenominator21 v N Y Z) (multiplier9_0 v N Y Z) (commonDenominator9 v N Y Z) (denominator_ne21 v N Y Z h) (common_ne v N Y Z h) (common_product0 v N Y Z)
  have e1 := FirstFluxCommonDenominator.fraction (coefficientNumerator22 v N Y Z) (coefficientDenominator22 v N Y Z) (multiplier9_1 v N Y Z) (commonDenominator9 v N Y Z) (denominator_ne22 v N Y Z h) (common_ne v N Y Z h) (common_product1 v N Y Z)
  have e2 := FirstFluxCommonDenominator.fraction (coefficientNumerator23 v N Y Z) (coefficientDenominator23 v N Y Z) (multiplier9_2 v N Y Z) (commonDenominator9 v N Y Z) (denominator_ne23 v N Y Z h) (common_ne v N Y Z h) (common_product2 v N Y Z)
  simp only [originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul,pow_zero,pow_one]
  simp only [originalCoefficient21,originalCoefficient22,originalCoefficient23]
  rw [e0,e1,e2]
  simp only [jointNumerator9,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem quotient_binding (v N Y Z : K) (h : Regular v N Y Z) :
    originalPrimitive9 v N Y Z=(Y-v^2*N^2)*quotientValue9 v N Y Z := by
  rw [nested_common v N Y Z h,numerator_binding,quotientValue9,quotient_denominator_binding]
  field_simp [common_ne v N Y Z h,h.nonzero 0] <;> ring
theorem future_cross (v N Z : K) :
    quotientNumerator9 v N (v^2*N^2) Z*futureDenominator9 v N 1 Z=futureNumerator9 v N 1 Z*quotientDenominator9 v N (v^2*N^2) Z := by
  simp only [futureNumerator9,futureNumerator9part0,futureDenominator9,futureDenominator9part0,quotientNumerator9,quotientNumerator9part0,quotientNumerator9part1,quotientNumerator9part2,quotientNumerator9part3,quotientNumerator9part4,quotientNumerator9part5,quotientNumerator9part6,coefficientNumerator21,coefficientNumerator21part0,coefficientNumerator21part1,coefficientNumerator21part2,coefficientNumerator21part3,coefficientNumerator22,coefficientNumerator22part0,coefficientNumerator22part1,coefficientNumerator22part2,coefficientNumerator22part3,coefficientNumerator23,coefficientNumerator23part0,coefficientNumerator23part1,coefficientNumerator23part2,coefficientNumerator23part3,quotientDenominator9,quotientDenominator9part0,quotientDenominator9part1,quotientDenominator9part2] <;> ring
theorem future_denominator_binding (v N Z : K) : futureDenominator9 v N 1 Z=(-1 : K)*(atom v N 1 Z 1)^8*(atom v N 1 Z 2)^8*(atom v N 1 Z 3)^2*(atom v N 1 Z 4)^2*(atom v N 1 Z 5)^1 := by
  simp [futureDenominator9,futureDenominator9part0,atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> ring
theorem future_denominator_ne (v N Z : K) (h : Regular v N (v^2*N^2) Z) : futureDenominator9 v N 1 Z≠0 := by
  rw [future_denominator_binding]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 8 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 1))) (pow_ne_zero 8 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 2))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 3))) (pow_ne_zero 2 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 4))) (pow_ne_zero 1 (by simpa [atom,atom0,atom0part0,atom1,atom1part0,atom2,atom2part0,atom3,atom3part0,atom4,atom4part0,atom5,atom5part0,atom6,atom6part0,atom7,atom7part0,atom8,atom8part0,atom9,atom9part0,atom10,atom10part0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using h.nonzero 5))
theorem future_binding (v N Z : K) (h : Regular v N (v^2*N^2) Z) :
    quotientValue9 v N (v^2*N^2) Z=futureValue9 v N 1 Z := by
  exact (div_eq_div_iff (quotient_denominator_ne v N (v^2*N^2) Z h) (future_denominator_ne v N Z h)).mpr (future_cross v N Z)
#print axioms quotient_binding
#print axioms future_binding
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.F9
