import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat09
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne21 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator21 v N Y Z ≠ 0 := by
  have he : coefficientDenominator21 v N Y Z = denominatorProduct21 v N Y Z := by
    change coefficientDenominator21 v N Y Z = (-1 : K)*((N))^4*((v))^4*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator21,coefficientDenominator21part0,coefficientDenominator21part1,coefficientDenominator21part2] <;> ring
  rw [he]
  unfold denominatorProduct21
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_ne22 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator22 v N Y Z ≠ 0 := by
  have he : coefficientDenominator22 v N Y Z = denominatorProduct22 v N Y Z := by
    change coefficientDenominator22 v N Y Z = (-1 : K)*((N))^6*((v))^6*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator22,coefficientDenominator22part0,coefficientDenominator22part1,coefficientDenominator22part2] <;> ring
  rw [he]
  unfold denominatorProduct22
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 6 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_ne23 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator23 v N Y Z ≠ 0 := by
  have he : coefficientDenominator23 v N Y Z = denominatorProduct23 v N Y Z := by
    change coefficientDenominator23 v N Y Z = (1 : K)*((N))^8*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2] <;> ring
  rw [he]
  unfold denominatorProduct23
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator21 v N Y Z*multiplier9_0 v N Y Z = commonDenominator9 v N Y Z := by
  simp only [coefficientDenominator21,coefficientDenominator21part0,coefficientDenominator21part1,coefficientDenominator21part2,coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,multiplier9_0,multiplier9_0part0,commonDenominator9] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator22 v N Y Z*multiplier9_1 v N Y Z = commonDenominator9 v N Y Z := by
  simp only [coefficientDenominator22,coefficientDenominator22part0,coefficientDenominator22part1,coefficientDenominator22part2,coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,multiplier9_1,multiplier9_1part0,commonDenominator9] <;> ring
theorem common_product2 (v N Y Z : K) : coefficientDenominator23 v N Y Z*multiplier9_2 v N Y Z = commonDenominator9 v N Y Z := by
  simp only [coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,multiplier9_2,multiplier9_2part0,commonDenominator9] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive9 v N Y Z = jointNumerator9 v N Y Z/(commonDenominator9 v N Y Z*Y^1) := by
  have hc : commonDenominator9 v N Y Z ≠ 0 := denominator_ne23 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator21 v N Y Z) (coefficientDenominator21 v N Y Z) (multiplier9_0 v N Y Z) (commonDenominator9 v N Y Z) (denominator_ne21 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator22 v N Y Z) (coefficientDenominator22 v N Y Z) (multiplier9_1 v N Y Z) (commonDenominator9 v N Y Z) (denominator_ne22 v N Y Z h) hc (common_product1 v N Y Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator23 v N Y Z) (coefficientDenominator23 v N Y Z) (multiplier9_2 v N Y Z) (commonDenominator9 v N Y Z) (denominator_ne23 v N Y Z h) hc (common_product2 v N Y Z)
  simp only [originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient21,originalCoefficient22,originalCoefficient23]
  rw [e0,e1,e2]
  simp only [jointNumerator9,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator9 v N Y Z ≠ 0 := by
  have he : flatDenominator9 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^8*(atom v N Y Z 2)^8*(atom v N Y Z 3)^2*(atom v N Y Z 4)^2*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1*(atom v N Y Z 7)^1*(atom v N Y Z 8)^1*(atom v N Y Z 9)^2*(atom v N Y Z 10)^2 := by
    change flatDenominator9 v N Y Z = (1 : K)*((Y))^1*((N))^8*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [flatDenominator9,flatDenominator9part0,flatDenominator9part1,flatDenominator9part2] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator9 v N Y Z*flatDenominator9 v N Y Z = flatNumerator9 v N Y Z*(commonDenominator9 v N Y Z*Y^1) := by
  simp only [flatNumerator9,flatNumerator9part0,flatNumerator9part1,flatNumerator9part2,flatNumerator9part3,flatNumerator9part4,flatNumerator9part5,flatNumerator9part6,flatNumerator9part7,flatNumerator9part8,flatNumerator9part9,flatNumerator9part10,flatDenominator9,flatDenominator9part0,flatDenominator9part1,flatDenominator9part2,jointNumerator9,commonDenominator9,coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,coefficientNumerator21,coefficientNumerator21part0,coefficientNumerator21part1,coefficientNumerator21part2,coefficientNumerator21part3,coefficientNumerator22,coefficientNumerator22part0,coefficientNumerator22part1,coefficientNumerator22part2,coefficientNumerator22part3,coefficientNumerator23,coefficientNumerator23part0,coefficientNumerator23part1,coefficientNumerator23part2,coefficientNumerator23part3,multiplier9_0,multiplier9_0part0,multiplier9_1,multiplier9_1part0,multiplier9_2,multiplier9_2part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive9 v N Y Z = flatValue9 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue9]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne23 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat09
