import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat00
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne0 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator0 v N Y Z ≠ 0 := by
  have he : coefficientDenominator0 v N Y Z = denominatorProduct0 v N Y Z := by
    change coefficientDenominator0 v N Y Z = (1 : K)*((N))^6*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [coefficientDenominator0] <;> ring
  rw [he]
  unfold denominatorProduct0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem denominator_ne1 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator1 v N Y Z ≠ 0 := by
  have he : coefficientDenominator1 v N Y Z = denominatorProduct1 v N Y Z := by
    change coefficientDenominator1 v N Y Z = (1 : K)*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [coefficientDenominator1] <;> ring
  rw [he]
  unfold denominatorProduct1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem common_product0 (v N Y Z : K) : coefficientDenominator0 v N Y Z*multiplier0_0 v N Y Z = commonDenominator0 v N Y Z := by
  simp only [coefficientDenominator0,coefficientDenominator1,multiplier0_0,multiplier0_0part0,commonDenominator0] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator1 v N Y Z*multiplier0_1 v N Y Z = commonDenominator0 v N Y Z := by
  simp only [coefficientDenominator1,multiplier0_1,multiplier0_1part0,commonDenominator0] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive0 v N Y Z = jointNumerator0 v N Y Z/(commonDenominator0 v N Y Z*Y^1) := by
  have hc : commonDenominator0 v N Y Z ≠ 0 := denominator_ne1 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator0 v N Y Z) (coefficientDenominator0 v N Y Z) (multiplier0_0 v N Y Z) (commonDenominator0 v N Y Z) (denominator_ne0 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator1 v N Y Z) (coefficientDenominator1 v N Y Z) (multiplier0_1 v N Y Z) (commonDenominator0 v N Y Z) (denominator_ne1 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient0,originalCoefficient1]
  rw [e0,e1]
  simp only [jointNumerator0,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator0 v N Y Z ≠ 0 := by
  have he : flatDenominator0 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^8*(atom v N Y Z 2)^10*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1 := by
    change flatDenominator0 v N Y Z = (1 : K)*((Y))^1*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [flatDenominator0,flatDenominator0part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem flat_cross (v N Y Z : K) : jointNumerator0 v N Y Z*flatDenominator0 v N Y Z = flatNumerator0 v N Y Z*(commonDenominator0 v N Y Z*Y^1) := by
  simp only [flatNumerator0,flatNumerator0part0,flatDenominator0,flatDenominator0part0,jointNumerator0,commonDenominator0,coefficientDenominator1,coefficientNumerator0,coefficientNumerator1,multiplier0_0,multiplier0_0part0,multiplier0_1,multiplier0_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive0 v N Y Z = flatValue0 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue0]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne1 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat00
