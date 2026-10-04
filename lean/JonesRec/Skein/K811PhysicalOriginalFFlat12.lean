import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat12
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne29 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator29 v N Y Z ≠ 0 := by
  have he : coefficientDenominator29 v N Y Z = denominatorProduct29 v N Y Z := by
    change coefficientDenominator29 v N Y Z = (1 : K)*((N))^2*((v))^1*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator29] <;> ring
  rw [he]
  unfold denominatorProduct29
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1))) (pow_ne_zero 1 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_ne30 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator30 v N Y Z ≠ 0 := by
  have he : coefficientDenominator30 v N Y Z = denominatorProduct30 v N Y Z := by
    change coefficientDenominator30 v N Y Z = (1 : K)*((N))^4*((v))^3*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator30] <;> ring
  rw [he]
  unfold denominatorProduct30
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 3 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator29 v N Y Z*multiplier12_0 v N Y Z = commonDenominator12 v N Y Z := by
  simp only [coefficientDenominator29,coefficientDenominator30,multiplier12_0,multiplier12_0part0,commonDenominator12] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator30 v N Y Z*multiplier12_1 v N Y Z = commonDenominator12 v N Y Z := by
  simp only [coefficientDenominator30,multiplier12_1,multiplier12_1part0,commonDenominator12] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive12 v N Y Z = jointNumerator12 v N Y Z/(commonDenominator12 v N Y Z*Y^0) := by
  have hc : commonDenominator12 v N Y Z ≠ 0 := denominator_ne30 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator29 v N Y Z) (coefficientDenominator29 v N Y Z) (multiplier12_0 v N Y Z) (commonDenominator12 v N Y Z) (denominator_ne29 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator30 v N Y Z) (coefficientDenominator30 v N Y Z) (multiplier12_1 v N Y Z) (commonDenominator12 v N Y Z) (denominator_ne30 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient29,originalCoefficient30]
  rw [e0,e1]
  simp only [jointNumerator12,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator12 v N Y Z ≠ 0 := by
  have he : flatDenominator12 v N Y Z = (1 : K)*(atom v N Y Z 1)^4*(atom v N Y Z 2)^3*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1*(atom v N Y Z 9)^1*(atom v N Y Z 10)^1 := by
    change flatDenominator12 v N Y Z = (1 : K)*((N))^4*((v))^3*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [flatDenominator12,flatDenominator12part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 3 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator12 v N Y Z*flatDenominator12 v N Y Z = flatNumerator12 v N Y Z*(commonDenominator12 v N Y Z*Y^0) := by
  simp only [flatNumerator12,flatNumerator12part0,flatDenominator12,flatDenominator12part0,jointNumerator12,commonDenominator12,coefficientDenominator30,coefficientNumerator29,coefficientNumerator30,multiplier12_0,multiplier12_0part0,multiplier12_1,multiplier12_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive12 v N Y Z = flatValue12 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue12]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne30 v N Y Z h) (pow_ne_zero 0 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat12
