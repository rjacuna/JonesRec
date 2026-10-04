import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat04
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne10 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator10 v N Y Z ≠ 0 := by
  have he : coefficientDenominator10 v N Y Z = denominatorProduct10 v N Y Z := by
    change coefficientDenominator10 v N Y Z = (1 : K)*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1
    simp only [coefficientDenominator10] <;> ring
  rw [he]
  unfold denominatorProduct10
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))
theorem denominator_ne11 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator11 v N Y Z ≠ 0 := by
  have he : coefficientDenominator11 v N Y Z = denominatorProduct11 v N Y Z := by
    change coefficientDenominator11 v N Y Z = (1 : K)*((N))^10*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1
    simp only [coefficientDenominator11] <;> ring
  rw [he]
  unfold denominatorProduct11
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))
theorem common_product0 (v N Y Z : K) : coefficientDenominator10 v N Y Z*multiplier4_0 v N Y Z = commonDenominator4 v N Y Z := by
  simp only [coefficientDenominator10,coefficientDenominator11,multiplier4_0,multiplier4_0part0,commonDenominator4] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator11 v N Y Z*multiplier4_1 v N Y Z = commonDenominator4 v N Y Z := by
  simp only [coefficientDenominator11,multiplier4_1,multiplier4_1part0,commonDenominator4] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive4 v N Y Z = jointNumerator4 v N Y Z/(commonDenominator4 v N Y Z*Y^0) := by
  have hc : commonDenominator4 v N Y Z ≠ 0 := denominator_ne11 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator10 v N Y Z) (coefficientDenominator10 v N Y Z) (multiplier4_0 v N Y Z) (commonDenominator4 v N Y Z) (denominator_ne10 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator11 v N Y Z) (coefficientDenominator11 v N Y Z) (multiplier4_1 v N Y Z) (commonDenominator4 v N Y Z) (denominator_ne11 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient10,originalCoefficient11]
  rw [e0,e1]
  simp only [jointNumerator4,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator4 v N Y Z ≠ 0 := by
  have he : flatDenominator4 v N Y Z = (1 : K)*(atom v N Y Z 1)^10*(atom v N Y Z 2)^12*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1 := by
    change flatDenominator4 v N Y Z = (1 : K)*((N))^10*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1
    simp only [flatDenominator4,flatDenominator4part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))
theorem flat_cross (v N Y Z : K) : jointNumerator4 v N Y Z*flatDenominator4 v N Y Z = flatNumerator4 v N Y Z*(commonDenominator4 v N Y Z*Y^0) := by
  simp only [flatNumerator4,flatNumerator4part0,flatDenominator4,flatDenominator4part0,jointNumerator4,commonDenominator4,coefficientDenominator11,coefficientNumerator10,coefficientNumerator11,multiplier4_0,multiplier4_0part0,multiplier4_1,multiplier4_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive4 v N Y Z = flatValue4 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue4]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne11 v N Y Z h) (pow_ne_zero 0 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat04
