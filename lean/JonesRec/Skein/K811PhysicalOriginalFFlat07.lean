import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat07
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne17 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator17 v N Y Z ≠ 0 := by
  have he : coefficientDenominator17 v N Y Z = denominatorProduct17 v N Y Z := by
    change coefficientDenominator17 v N Y Z = (-1 : K)*((N))^8*((v))^12*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [coefficientDenominator17] <;> ring
  rw [he]
  unfold denominatorProduct17
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 12 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem denominator_ne18 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator18 v N Y Z ≠ 0 := by
  have he : coefficientDenominator18 v N Y Z = denominatorProduct18 v N Y Z := by
    change coefficientDenominator18 v N Y Z = (-1 : K)*((N))^10*((v))^14*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [coefficientDenominator18] <;> ring
  rw [he]
  unfold denominatorProduct18
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 14 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem common_product0 (v N Y Z : K) : coefficientDenominator17 v N Y Z*multiplier7_0 v N Y Z = commonDenominator7 v N Y Z := by
  simp only [coefficientDenominator17,coefficientDenominator18,multiplier7_0,multiplier7_0part0,commonDenominator7] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator18 v N Y Z*multiplier7_1 v N Y Z = commonDenominator7 v N Y Z := by
  simp only [coefficientDenominator18,multiplier7_1,multiplier7_1part0,commonDenominator7] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive7 v N Y Z = jointNumerator7 v N Y Z/(commonDenominator7 v N Y Z*Y^1) := by
  have hc : commonDenominator7 v N Y Z ≠ 0 := denominator_ne18 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator17 v N Y Z) (coefficientDenominator17 v N Y Z) (multiplier7_0 v N Y Z) (commonDenominator7 v N Y Z) (denominator_ne17 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator18 v N Y Z) (coefficientDenominator18 v N Y Z) (multiplier7_1 v N Y Z) (commonDenominator7 v N Y Z) (denominator_ne18 v N Y Z h) hc (common_product1 v N Y Z)
  simp only [originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient17,originalCoefficient18]
  rw [e0,e1]
  simp only [jointNumerator7,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator7 v N Y Z ≠ 0 := by
  have he : flatDenominator7 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^10*(atom v N Y Z 2)^14*(atom v N Y Z 3)^1*(atom v N Y Z 4)^1*(atom v N Y Z 5)^1 := by
    change flatDenominator7 v N Y Z = (1 : K)*((Y))^1*((N))^10*((v))^14*((((-1 : K))+(v^(2 : ℕ)*N)))^1*((((1 : K))+(v^(2 : ℕ)*N)))^1*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1
    simp only [flatDenominator7,flatDenominator7part0] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 10 (h.nonzero 1))) (pow_ne_zero 14 (h.nonzero 2))) (pow_ne_zero 1 (h.nonzero 3))) (pow_ne_zero 1 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))
theorem flat_cross (v N Y Z : K) : jointNumerator7 v N Y Z*flatDenominator7 v N Y Z = flatNumerator7 v N Y Z*(commonDenominator7 v N Y Z*Y^1) := by
  simp only [flatNumerator7,flatNumerator7part0,flatNumerator7part1,flatDenominator7,flatDenominator7part0,jointNumerator7,commonDenominator7,coefficientDenominator18,coefficientNumerator17,coefficientNumerator18,multiplier7_0,multiplier7_0part0,multiplier7_1,multiplier7_1part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive7 v N Y Z = flatValue7 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue7]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne18 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat07
