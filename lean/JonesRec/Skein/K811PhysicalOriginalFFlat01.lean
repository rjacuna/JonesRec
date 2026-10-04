import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat01
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne3 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator3 v N Y Z ≠ 0 := by
  have he : coefficientDenominator3 v N Y Z = denominatorProduct3 v N Y Z := by
    change coefficientDenominator3 v N Y Z = (1 : K)*((N))^8*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [coefficientDenominator3] <;> ring
  rw [he]
  unfold denominatorProduct3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem denominator_ne4 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator4 v N Y Z ≠ 0 := by
  have he : coefficientDenominator4 v N Y Z = denominatorProduct4 v N Y Z := by
    change coefficientDenominator4 v N Y Z = (1 : K)*((N))^10*((v))^14*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [coefficientDenominator4] <;> ring
  rw [he]
  unfold denominatorProduct4
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 14 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem common_product0 (v N Y Z : K) : coefficientDenominator3 v N Y Z*multiplier1_0 v N Y Z = commonDenominator1 v N Y Z := by
  simp only [coefficientDenominator3,coefficientDenominator4,multiplier1_0,multiplier1_0part0,commonDenominator1] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator4 v N Y Z*multiplier1_1 v N Y Z = commonDenominator1 v N Y Z := by
  simp only [coefficientDenominator4,multiplier1_1,multiplier1_1part0,commonDenominator1] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive1 v N Y Z = jointNumerator1 v N Y Z/(commonDenominator1 v N Y Z*Y^1) := by
  have hc : commonDenominator1 v N Y Z ≠ 0 := denominator_ne4 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator3 v N Y Z) (coefficientDenominator3 v N Y Z) (multiplier1_0 v N Y Z) (commonDenominator1 v N Y Z) (denominator_ne3 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator4 v N Y Z) (coefficientDenominator4 v N Y Z) (multiplier1_1 v N Y Z) (commonDenominator1 v N Y Z) (denominator_ne4 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient3,originalCoefficient4]
  rw [e0,e1]
  simp only [jointNumerator1,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator1 v N Y Z ≠ 0 := by
  have he : flatDenominator1 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^10*(atom v N Y Z 2)^14*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1 := by
    change flatDenominator1 v N Y Z = (1 : K)*((Y))^1*((N))^10*((v))^14*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [flatDenominator1,flatDenominator1part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 14 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem flat_cross (v N Y Z : K) : jointNumerator1 v N Y Z*flatDenominator1 v N Y Z = flatNumerator1 v N Y Z*(commonDenominator1 v N Y Z*Y^1) := by
  simp only [flatNumerator1,flatNumerator1part0,flatNumerator1part1,flatDenominator1,flatDenominator1part0,jointNumerator1,commonDenominator1,coefficientDenominator4,coefficientNumerator3,coefficientNumerator4,multiplier1_0,multiplier1_0part0,multiplier1_1,multiplier1_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive1 v N Y Z = flatValue1 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue1]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne4 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat01
