import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat10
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
theorem denominator_ne24 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator24 v N Y Z ≠ 0 := by
  have he : coefficientDenominator24 v N Y Z = denominatorProduct24 v N Y Z := by
    change coefficientDenominator24 v N Y Z = (1 : K)*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [coefficientDenominator24] <;> ring
  rw [he]
  unfold denominatorProduct24
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem denominator_ne25 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator25 v N Y Z ≠ 0 := by
  have he : coefficientDenominator25 v N Y Z = denominatorProduct25 v N Y Z := by
    change coefficientDenominator25 v N Y Z = (-1 : K)*((N))^10*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [coefficientDenominator25] <;> ring
  rw [he]
  unfold denominatorProduct25
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem common_product0 (v N Y Z : K) : coefficientDenominator12 v N Y Z*multiplier10_0 v N Y Z = commonDenominator10 v N Y Z := by
  simp only [coefficientDenominator12,coefficientDenominator25,multiplier10_0,multiplier10_0part0,commonDenominator10] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator24 v N Y Z*multiplier10_1 v N Y Z = commonDenominator10 v N Y Z := by
  simp only [coefficientDenominator24,coefficientDenominator25,multiplier10_1,multiplier10_1part0,commonDenominator10] <;> ring
theorem common_product2 (v N Y Z : K) : coefficientDenominator25 v N Y Z*multiplier10_2 v N Y Z = commonDenominator10 v N Y Z := by
  simp only [coefficientDenominator25,multiplier10_2,multiplier10_2part0,commonDenominator10] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive10 v N Y Z = jointNumerator10 v N Y Z/(commonDenominator10 v N Y Z*Y^1) := by
  have hc : commonDenominator10 v N Y Z ≠ 0 := denominator_ne25 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator12 v N Y Z) (coefficientDenominator12 v N Y Z) (multiplier10_0 v N Y Z) (commonDenominator10 v N Y Z) (denominator_ne12 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator24 v N Y Z) (coefficientDenominator24 v N Y Z) (multiplier10_1 v N Y Z) (commonDenominator10 v N Y Z) (denominator_ne24 v N Y Z h) hc (common_product1 v N Y Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator25 v N Y Z) (coefficientDenominator25 v N Y Z) (multiplier10_2 v N Y Z) (commonDenominator10 v N Y Z) (denominator_ne25 v N Y Z h) hc (common_product2 v N Y Z)
  simp only [originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient12,originalCoefficient24,originalCoefficient25]
  rw [e0,e1,e2]
  simp only [jointNumerator10,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator10 v N Y Z ≠ 0 := by
  have he : flatDenominator10 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^10*(atom v N Y Z 2)^12*(atom v N Y Z 3)^2*(atom v N Y Z 4)^2*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1*(atom v N Y Z 7)^1*(atom v N Y Z 8)^1 := by
    change flatDenominator10 v N Y Z = (1 : K)*((Y))^1*((N))^10*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1
    simp only [flatDenominator10,flatDenominator10part0,flatDenominator10part1] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))
theorem flat_cross (v N Y Z : K) : jointNumerator10 v N Y Z*flatDenominator10 v N Y Z = flatNumerator10 v N Y Z*(commonDenominator10 v N Y Z*Y^1) := by
  simp only [flatNumerator10,flatNumerator10part0,flatNumerator10part1,flatNumerator10part2,flatNumerator10part3,flatNumerator10part4,flatNumerator10part5,flatDenominator10,flatDenominator10part0,flatDenominator10part1,jointNumerator10,commonDenominator10,coefficientDenominator25,coefficientNumerator12,coefficientNumerator24,coefficientNumerator25,multiplier10_0,multiplier10_0part0,multiplier10_1,multiplier10_1part0,multiplier10_2,multiplier10_2part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive10 v N Y Z = flatValue10 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue10]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne25 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat10
