import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat11
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne26 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator26 v N Y Z ≠ 0 := by
  have he : coefficientDenominator26 v N Y Z = denominatorProduct26 v N Y Z := by
    change coefficientDenominator26 v N Y Z = (1 : K)*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator26] <;> ring
  rw [he]
  unfold denominatorProduct26
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_ne27 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator27 v N Y Z ≠ 0 := by
  have he : coefficientDenominator27 v N Y Z = denominatorProduct27 v N Y Z := by
    change coefficientDenominator27 v N Y Z = (1 : K)*((v))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator27] <;> ring
  rw [he]
  unfold denominatorProduct27
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem denominator_ne28 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator28 v N Y Z ≠ 0 := by
  have he : coefficientDenominator28 v N Y Z = denominatorProduct28 v N Y Z := by
    change coefficientDenominator28 v N Y Z = (1 : K)*((N))^2*((v))^4*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [coefficientDenominator28] <;> ring
  rw [he]
  unfold denominatorProduct28
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator26 v N Y Z*multiplier11_0 v N Y Z = commonDenominator11 v N Y Z := by
  simp only [coefficientDenominator26,coefficientDenominator28,multiplier11_0,multiplier11_0part0,commonDenominator11] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator27 v N Y Z*multiplier11_1 v N Y Z = commonDenominator11 v N Y Z := by
  simp only [coefficientDenominator27,coefficientDenominator28,multiplier11_1,multiplier11_1part0,commonDenominator11] <;> ring
theorem common_product2 (v N Y Z : K) : coefficientDenominator28 v N Y Z*multiplier11_2 v N Y Z = commonDenominator11 v N Y Z := by
  simp only [coefficientDenominator28,multiplier11_2,multiplier11_2part0,commonDenominator11] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive11 v N Y Z = jointNumerator11 v N Y Z/(commonDenominator11 v N Y Z*Y^1) := by
  have hc : commonDenominator11 v N Y Z ≠ 0 := denominator_ne28 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator26 v N Y Z) (coefficientDenominator26 v N Y Z) (multiplier11_0 v N Y Z) (commonDenominator11 v N Y Z) (denominator_ne26 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator27 v N Y Z) (coefficientDenominator27 v N Y Z) (multiplier11_1 v N Y Z) (commonDenominator11 v N Y Z) (denominator_ne27 v N Y Z h) hc (common_product1 v N Y Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator28 v N Y Z) (coefficientDenominator28 v N Y Z) (multiplier11_2 v N Y Z) (commonDenominator11 v N Y Z) (denominator_ne28 v N Y Z h) hc (common_product2 v N Y Z)
  simp only [originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient26,originalCoefficient27,originalCoefficient28]
  rw [e0,e1,e2]
  simp only [jointNumerator11,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator11 v N Y Z ≠ 0 := by
  have he : flatDenominator11 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^2*(atom v N Y Z 2)^4*(atom v N Y Z 5)^1*(atom v N Y Z 7)^1*(atom v N Y Z 8)^1*(atom v N Y Z 9)^2*(atom v N Y Z 10)^2 := by
    change flatDenominator11 v N Y Z = (1 : K)*((Y))^1*((N))^2*((v))^4*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^2
    simp only [flatDenominator11,flatDenominator11part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 2 (h.nonzero 9))) (pow_ne_zero 2 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator11 v N Y Z*flatDenominator11 v N Y Z = flatNumerator11 v N Y Z*(commonDenominator11 v N Y Z*Y^1) := by
  simp only [flatNumerator11,flatNumerator11part0,flatNumerator11part1,flatDenominator11,flatDenominator11part0,jointNumerator11,commonDenominator11,coefficientDenominator28,coefficientNumerator26,coefficientNumerator27,coefficientNumerator28,multiplier11_0,multiplier11_0part0,multiplier11_1,multiplier11_1part0,multiplier11_2,multiplier11_2part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive11 v N Y Z = flatValue11 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue11]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne28 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat11
