import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat02
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne5 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator5 v N Y Z ≠ 0 := by
  have he : coefficientDenominator5 v N Y Z = denominatorProduct5 v N Y Z := by
    change coefficientDenominator5 v N Y Z = (1 : K)*((N))^6*((v))^6*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1
    simp only [coefficientDenominator5] <;> ring
  rw [he]
  unfold denominatorProduct5
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 6 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))
theorem denominator_ne6 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator6 v N Y Z ≠ 0 := by
  have he : coefficientDenominator6 v N Y Z = denominatorProduct6 v N Y Z := by
    change coefficientDenominator6 v N Y Z = (1 : K)*((N))^8*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1
    simp only [coefficientDenominator6] <;> ring
  rw [he]
  unfold denominatorProduct6
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))
theorem common_product0 (v N Y Z : K) : coefficientDenominator5 v N Y Z*multiplier2_0 v N Y Z = commonDenominator2 v N Y Z := by
  simp only [coefficientDenominator5,coefficientDenominator6,multiplier2_0,multiplier2_0part0,commonDenominator2] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator6 v N Y Z*multiplier2_1 v N Y Z = commonDenominator2 v N Y Z := by
  simp only [coefficientDenominator6,multiplier2_1,multiplier2_1part0,commonDenominator2] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive2 v N Y Z = jointNumerator2 v N Y Z/(commonDenominator2 v N Y Z*Y^0) := by
  have hc : commonDenominator2 v N Y Z ≠ 0 := denominator_ne6 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator5 v N Y Z) (coefficientDenominator5 v N Y Z) (multiplier2_0 v N Y Z) (commonDenominator2 v N Y Z) (denominator_ne5 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator6 v N Y Z) (coefficientDenominator6 v N Y Z) (multiplier2_1 v N Y Z) (commonDenominator2 v N Y Z) (denominator_ne6 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient5,originalCoefficient6]
  rw [e0,e1]
  simp only [jointNumerator2,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator2 v N Y Z ≠ 0 := by
  have he : flatDenominator2 v N Y Z = (1 : K)*(atom v N Y Z 1)^8*(atom v N Y Z 2)^8*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1 := by
    change flatDenominator2 v N Y Z = (1 : K)*((N))^8*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1
    simp only [flatDenominator2,flatDenominator2part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))
theorem flat_cross (v N Y Z : K) : jointNumerator2 v N Y Z*flatDenominator2 v N Y Z = flatNumerator2 v N Y Z*(commonDenominator2 v N Y Z*Y^0) := by
  simp only [flatNumerator2,flatNumerator2part0,flatDenominator2,flatDenominator2part0,jointNumerator2,commonDenominator2,coefficientDenominator6,coefficientNumerator5,coefficientNumerator6,multiplier2_0,multiplier2_0part0,multiplier2_1,multiplier2_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive2 v N Y Z = flatValue2 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue2]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne6 v N Y Z h) (pow_ne_zero 0 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat02
