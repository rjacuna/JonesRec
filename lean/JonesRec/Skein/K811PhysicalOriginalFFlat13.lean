import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat13
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne31 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator31 v N Y Z ≠ 0 := by
  have he : coefficientDenominator31 v N Y Z = denominatorProduct31 v N Y Z := by
    change coefficientDenominator31 v N Y Z = (-1 : K)*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2] <;> ring
  rw [he]
  unfold denominatorProduct31
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_ne32 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator32 v N Y Z ≠ 0 := by
  have he : coefficientDenominator32 v N Y Z = denominatorProduct32 v N Y Z := by
    change coefficientDenominator32 v N Y Z = (-1 : K)*((N))^2*((v))^1*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2] <;> ring
  rw [he]
  unfold denominatorProduct32
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 1 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_ne33 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator33 v N Y Z ≠ 0 := by
  have he : coefficientDenominator33 v N Y Z = denominatorProduct33 v N Y Z := by
    change coefficientDenominator33 v N Y Z = (1 : K)*((N))^4*((v))^3*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2] <;> ring
  rw [he]
  unfold denominatorProduct33
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 3 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator31 v N Y Z*multiplier13_0 v N Y Z = commonDenominator13 v N Y Z := by
  simp only [coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,multiplier13_0,multiplier13_0part0,commonDenominator13] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator32 v N Y Z*multiplier13_1 v N Y Z = commonDenominator13 v N Y Z := by
  simp only [coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,multiplier13_1,multiplier13_1part0,commonDenominator13] <;> ring
theorem common_product2 (v N Y Z : K) : coefficientDenominator33 v N Y Z*multiplier13_2 v N Y Z = commonDenominator13 v N Y Z := by
  simp only [coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,multiplier13_2,multiplier13_2part0,commonDenominator13] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive13 v N Y Z = jointNumerator13 v N Y Z/(commonDenominator13 v N Y Z*Y^1) := by
  have hc : commonDenominator13 v N Y Z ≠ 0 := denominator_ne33 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator31 v N Y Z) (coefficientDenominator31 v N Y Z) (multiplier13_0 v N Y Z) (commonDenominator13 v N Y Z) (denominator_ne31 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator32 v N Y Z) (coefficientDenominator32 v N Y Z) (multiplier13_1 v N Y Z) (commonDenominator13 v N Y Z) (denominator_ne32 v N Y Z h) hc (common_product1 v N Y Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator33 v N Y Z) (coefficientDenominator33 v N Y Z) (multiplier13_2 v N Y Z) (commonDenominator13 v N Y Z) (denominator_ne33 v N Y Z h) hc (common_product2 v N Y Z)
  simp only [originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient31,originalCoefficient32,originalCoefficient33]
  rw [e0,e1,e2]
  simp only [jointNumerator13,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator13 v N Y Z ≠ 0 := by
  have he : flatDenominator13 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^4*(atom v N Y Z 2)^3*(atom v N Y Z 3)^2*(atom v N Y Z 4)^2*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1*(atom v N Y Z 7)^1*(atom v N Y Z 8)^1*(atom v N Y Z 9)^2*(atom v N Y Z 10)^2 := by
    change flatDenominator13 v N Y Z = (1 : K)*((Y))^1*((N))^4*((v))^3*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [flatDenominator13,flatDenominator13part0,flatDenominator13part1,flatDenominator13part2] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 3 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator13 v N Y Z*flatDenominator13 v N Y Z = flatNumerator13 v N Y Z*(commonDenominator13 v N Y Z*Y^1) := by
  simp only [flatNumerator13,flatNumerator13part0,flatNumerator13part1,flatNumerator13part2,flatNumerator13part3,flatNumerator13part4,flatNumerator13part5,flatNumerator13part6,flatNumerator13part7,flatNumerator13part8,flatNumerator13part9,flatDenominator13,flatDenominator13part0,flatDenominator13part1,flatDenominator13part2,jointNumerator13,commonDenominator13,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,multiplier13_0,multiplier13_0part0,multiplier13_1,multiplier13_1part0,multiplier13_2,multiplier13_2part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive13 v N Y Z = flatValue13 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue13]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne33 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat13
