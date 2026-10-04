import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat05
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne12 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator12 v N Y Z ≠ 0 := by
  have he : coefficientDenominator12 v N Y Z = denominatorProduct12 v N Y Z := by
    change coefficientDenominator12 v N Y Z = (-1 : K)*((N))^6*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [coefficientDenominator12] <;> ring
  rw [he]
  unfold denominatorProduct12
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem denominator_ne13 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator13 v N Y Z ≠ 0 := by
  have he : coefficientDenominator13 v N Y Z = denominatorProduct13 v N Y Z := by
    change coefficientDenominator13 v N Y Z = (-1 : K)*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [coefficientDenominator13] <;> ring
  rw [he]
  unfold denominatorProduct13
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem denominator_ne14 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator14 v N Y Z ≠ 0 := by
  have he : coefficientDenominator14 v N Y Z = denominatorProduct14 v N Y Z := by
    change coefficientDenominator14 v N Y Z = (1 : K)*((N))^10*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [coefficientDenominator14] <;> ring
  rw [he]
  unfold denominatorProduct14
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem common_product0 (v N Y Z : K) : coefficientDenominator12 v N Y Z*multiplier5_0 v N Y Z = commonDenominator5 v N Y Z := by
  simp only [coefficientDenominator12,coefficientDenominator14,multiplier5_0,multiplier5_0part0,commonDenominator5] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator13 v N Y Z*multiplier5_1 v N Y Z = commonDenominator5 v N Y Z := by
  simp only [coefficientDenominator13,coefficientDenominator14,multiplier5_1,multiplier5_1part0,commonDenominator5] <;> ring
theorem common_product2 (v N Y Z : K) : coefficientDenominator14 v N Y Z*multiplier5_2 v N Y Z = commonDenominator5 v N Y Z := by
  simp only [coefficientDenominator14,multiplier5_2,multiplier5_2part0,commonDenominator5] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive5 v N Y Z = jointNumerator5 v N Y Z/(commonDenominator5 v N Y Z*Y^1) := by
  have hc : commonDenominator5 v N Y Z ≠ 0 := denominator_ne14 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator12 v N Y Z) (coefficientDenominator12 v N Y Z) (multiplier5_0 v N Y Z) (commonDenominator5 v N Y Z) (denominator_ne12 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator13 v N Y Z) (coefficientDenominator13 v N Y Z) (multiplier5_1 v N Y Z) (commonDenominator5 v N Y Z) (denominator_ne13 v N Y Z h) hc (common_product1 v N Y Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator14 v N Y Z) (coefficientDenominator14 v N Y Z) (multiplier5_2 v N Y Z) (commonDenominator5 v N Y Z) (denominator_ne14 v N Y Z h) hc (common_product2 v N Y Z)
  simp only [originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient12,originalCoefficient13,originalCoefficient14]
  rw [e0,e1,e2]
  simp only [jointNumerator5,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator5 v N Y Z ≠ 0 := by
  have he : flatDenominator5 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^10*(atom v N Y Z 2)^12*(atom v N Y Z 3)^2*(atom v N Y Z 4)^2*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1*(atom v N Y Z 7)^1*(atom v N Y Z 8)^1 := by
    change flatDenominator5 v N Y Z = (1 : K)*((Y))^1*((N))^10*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [flatDenominator5,flatDenominator5part0,flatDenominator5part1] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem flat_cross (v N Y Z : K) : jointNumerator5 v N Y Z*flatDenominator5 v N Y Z = flatNumerator5 v N Y Z*(commonDenominator5 v N Y Z*Y^1) := by
  simp only [flatNumerator5,flatNumerator5part0,flatNumerator5part1,flatNumerator5part2,flatNumerator5part3,flatNumerator5part4,flatNumerator5part5,flatDenominator5,flatDenominator5part0,flatDenominator5part1,jointNumerator5,commonDenominator5,coefficientDenominator14,coefficientNumerator12,coefficientNumerator13,coefficientNumerator14,multiplier5_0,multiplier5_0part0,multiplier5_1,multiplier5_1part0,multiplier5_2,multiplier5_2part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive5 v N Y Z = flatValue5 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue5]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne14 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat05
