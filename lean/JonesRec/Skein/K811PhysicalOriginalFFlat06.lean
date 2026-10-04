import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat06
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne15 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator15 v N Y Z ≠ 0 := by
  have he : coefficientDenominator15 v N Y Z = denominatorProduct15 v N Y Z := by
    change coefficientDenominator15 v N Y Z = (1 : K)*((N))^6*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator15] <;> ring
  rw [he]
  unfold denominatorProduct15
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_ne16 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator16 v N Y Z ≠ 0 := by
  have he : coefficientDenominator16 v N Y Z = denominatorProduct16 v N Y Z := by
    change coefficientDenominator16 v N Y Z = (1 : K)*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator16] <;> ring
  rw [he]
  unfold denominatorProduct16
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator15 v N Y Z*multiplier6_0 v N Y Z = commonDenominator6 v N Y Z := by
  simp only [coefficientDenominator15,coefficientDenominator16,multiplier6_0,multiplier6_0part0,commonDenominator6] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator16 v N Y Z*multiplier6_1 v N Y Z = commonDenominator6 v N Y Z := by
  simp only [coefficientDenominator16,multiplier6_1,multiplier6_1part0,commonDenominator6] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive6 v N Y Z = jointNumerator6 v N Y Z/(commonDenominator6 v N Y Z*Y^1) := by
  have hc : commonDenominator6 v N Y Z ≠ 0 := denominator_ne16 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator15 v N Y Z) (coefficientDenominator15 v N Y Z) (multiplier6_0 v N Y Z) (commonDenominator6 v N Y Z) (denominator_ne15 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator16 v N Y Z) (coefficientDenominator16 v N Y Z) (multiplier6_1 v N Y Z) (commonDenominator6 v N Y Z) (denominator_ne16 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient15,originalCoefficient16]
  rw [e0,e1]
  simp only [jointNumerator6,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator6 v N Y Z ≠ 0 := by
  have he : flatDenominator6 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^8*(atom v N Y Z 2)^10*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1*(atom v N Y Z 9)^1*(atom v N Y Z 10)^1 := by
    change flatDenominator6 v N Y Z = (1 : K)*((Y))^1*((N))^8*((v))^10*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [flatDenominator6,flatDenominator6part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 10 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator6 v N Y Z*flatDenominator6 v N Y Z = flatNumerator6 v N Y Z*(commonDenominator6 v N Y Z*Y^1) := by
  simp only [flatNumerator6,flatNumerator6part0,flatNumerator6part1,flatDenominator6,flatDenominator6part0,jointNumerator6,commonDenominator6,coefficientDenominator16,coefficientNumerator15,coefficientNumerator16,multiplier6_0,multiplier6_0part0,multiplier6_1,multiplier6_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive6 v N Y Z = flatValue6 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue6]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne16 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat06
