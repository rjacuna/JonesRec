import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat08
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne19 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator19 v N Y Z ≠ 0 := by
  have he : coefficientDenominator19 v N Y Z = denominatorProduct19 v N Y Z := by
    change coefficientDenominator19 v N Y Z = (-1 : K)*((N))^2*((v))^6*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator19] <;> ring
  rw [he]
  unfold denominatorProduct19
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 6 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_ne20 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator20 v N Y Z ≠ 0 := by
  have he : coefficientDenominator20 v N Y Z = denominatorProduct20 v N Y Z := by
    change coefficientDenominator20 v N Y Z = (-1 : K)*((N))^4*((v))^8*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator20] <;> ring
  rw [he]
  unfold denominatorProduct20
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator19 v N Y Z*multiplier8_0 v N Y Z = commonDenominator8 v N Y Z := by
  simp only [coefficientDenominator19,coefficientDenominator20,multiplier8_0,multiplier8_0part0,commonDenominator8] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator20 v N Y Z*multiplier8_1 v N Y Z = commonDenominator8 v N Y Z := by
  simp only [coefficientDenominator20,multiplier8_1,multiplier8_1part0,commonDenominator8] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive8 v N Y Z = jointNumerator8 v N Y Z/(commonDenominator8 v N Y Z*Y^1) := by
  have hc : commonDenominator8 v N Y Z ≠ 0 := denominator_ne20 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator19 v N Y Z) (coefficientDenominator19 v N Y Z) (multiplier8_0 v N Y Z) (commonDenominator8 v N Y Z) (denominator_ne19 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator20 v N Y Z) (coefficientDenominator20 v N Y Z) (multiplier8_1 v N Y Z) (commonDenominator8 v N Y Z) (denominator_ne20 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient19,originalCoefficient20]
  rw [e0,e1]
  simp only [jointNumerator8,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator8 v N Y Z ≠ 0 := by
  have he : flatDenominator8 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^4*(atom v N Y Z 2)^8*(atom v N Y Z 5)^1*(atom v N Y Z 9)^1*(atom v N Y Z 10)^1 := by
    change flatDenominator8 v N Y Z = (1 : K)*((Y))^1*((N))^4*((v))^8*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [flatDenominator8,flatDenominator8part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator8 v N Y Z*flatDenominator8 v N Y Z = flatNumerator8 v N Y Z*(commonDenominator8 v N Y Z*Y^1) := by
  simp only [flatNumerator8,flatNumerator8part0,flatDenominator8,flatDenominator8part0,jointNumerator8,commonDenominator8,coefficientDenominator20,coefficientNumerator19,coefficientNumerator20,multiplier8_0,multiplier8_0part0,multiplier8_1,multiplier8_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive8 v N Y Z = flatValue8 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue8]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne20 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat08
