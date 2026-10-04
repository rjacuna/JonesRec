import JonesRec.Skein.K811PhysicalOriginalFFlatData
namespace JonesRec.Skein.K811PhysicalOriginalFFlat03
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (atom Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_ne7 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator7 v N Y Z ≠ 0 := by
  have he : coefficientDenominator7 v N Y Z = denominatorProduct7 v N Y Z := by
    change coefficientDenominator7 v N Y Z = (1 : K)*((N))^4*((v))^4*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator7] <;> ring
  rw [he]
  unfold denominatorProduct7
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 1))) (pow_ne_zero 4 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_ne8 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator8 v N Y Z ≠ 0 := by
  have he : coefficientDenominator8 v N Y Z = denominatorProduct8 v N Y Z := by
    change coefficientDenominator8 v N Y Z = (1 : K)*((N))^6*((v))^6*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator8] <;> ring
  rw [he]
  unfold denominatorProduct8
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 6 (h.nonzero 1))) (pow_ne_zero 6 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem denominator_ne9 (v N Y Z : K) (h : Regular v N Y Z) : coefficientDenominator9 v N Y Z ≠ 0 := by
  have he : coefficientDenominator9 v N Y Z = denominatorProduct9 v N Y Z := by
    change coefficientDenominator9 v N Y Z = (1 : K)*((N))^8*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [coefficientDenominator9] <;> ring
  rw [he]
  unfold denominatorProduct9
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem common_product0 (v N Y Z : K) : coefficientDenominator7 v N Y Z*multiplier3_0 v N Y Z = commonDenominator3 v N Y Z := by
  simp only [coefficientDenominator7,coefficientDenominator9,multiplier3_0,multiplier3_0part0,commonDenominator3] <;> ring
theorem common_product1 (v N Y Z : K) : coefficientDenominator8 v N Y Z*multiplier3_1 v N Y Z = commonDenominator3 v N Y Z := by
  simp only [coefficientDenominator8,coefficientDenominator9,multiplier3_1,multiplier3_1part0,commonDenominator3] <;> ring
theorem common_product2 (v N Y Z : K) : coefficientDenominator9 v N Y Z*multiplier3_2 v N Y Z = commonDenominator3 v N Y Z := by
  simp only [coefficientDenominator9,multiplier3_2,multiplier3_2part0,commonDenominator3] <;> ring
theorem nested_common (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive3 v N Y Z = jointNumerator3 v N Y Z/(commonDenominator3 v N Y Z*Y^1) := by
  have hc : commonDenominator3 v N Y Z ≠ 0 := denominator_ne9 v N Y Z h
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator7 v N Y Z) (coefficientDenominator7 v N Y Z) (multiplier3_0 v N Y Z) (commonDenominator3 v N Y Z) (denominator_ne7 v N Y Z h) hc (common_product0 v N Y Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator8 v N Y Z) (coefficientDenominator8 v N Y Z) (multiplier3_1 v N Y Z) (commonDenominator3 v N Y Z) (denominator_ne8 v N Y Z h) hc (common_product1 v N Y Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (coefficientNumerator9 v N Y Z) (coefficientDenominator9 v N Y Z) (multiplier3_2 v N Y Z) (commonDenominator3 v N Y Z) (denominator_ne9 v N Y Z h) hc (common_product2 v N Y Z)
  simp only [originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_div,inv_one,one_mul]
  simp only [originalCoefficient7,originalCoefficient8,originalCoefficient9]
  rw [e0,e1,e2]
  simp only [jointNumerator3,div_mul_eq_mul_div,← add_div,div_div,pow_zero,pow_one,mul_one]
theorem flat_denominator_ne (v N Y Z : K) (h : Regular v N Y Z) : flatDenominator3 v N Y Z ≠ 0 := by
  have he : flatDenominator3 v N Y Z = (1 : K)*(atom v N Y Z 0)^1*(atom v N Y Z 1)^8*(atom v N Y Z 2)^8*(atom v N Y Z 3)^2*(atom v N Y Z 4)^2*(atom v N Y Z 5)^1*(atom v N Y Z 6)^1*(atom v N Y Z 7)^1*(atom v N Y Z 8)^1*(atom v N Y Z 9)^1*(atom v N Y Z 10)^1 := by
    change flatDenominator3 v N Y Z = (1 : K)*((Y))^1*((N))^8*((v))^8*((((-1 : K))+(v^(2 : ℕ)*N)))^2*((((1 : K))+(v^(2 : ℕ)*N)))^2*((((-1 : K))+(v^(4 : ℕ)*N^(2 : ℕ)*Z)))^1*((((-1 : K))+((2 : K)*Z)))^1*((((-1 : K))+(v*N)))^1*((((1 : K))+(v*N)))^1*((((-1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1*((((1 : K))+(v^(3 : ℕ)*N^(2 : ℕ))))^1
    simp only [flatDenominator3,flatDenominator3part0,flatDenominator3part1] <;> ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0))) (pow_ne_zero 8 (h.nonzero 1))) (pow_ne_zero 8 (h.nonzero 2))) (pow_ne_zero 2 (h.nonzero 3))) (pow_ne_zero 2 (h.nonzero 4))) (pow_ne_zero 1 (h.nonzero 5))) (pow_ne_zero 1 (h.nonzero 6))) (pow_ne_zero 1 (h.nonzero 7))) (pow_ne_zero 1 (h.nonzero 8))) (pow_ne_zero 1 (h.nonzero 9))) (pow_ne_zero 1 (h.nonzero 10))
theorem flat_cross (v N Y Z : K) : jointNumerator3 v N Y Z*flatDenominator3 v N Y Z = flatNumerator3 v N Y Z*(commonDenominator3 v N Y Z*Y^1) := by
  simp only [flatNumerator3,flatNumerator3part0,flatNumerator3part1,flatNumerator3part2,flatNumerator3part3,flatNumerator3part4,flatNumerator3part5,flatDenominator3,flatDenominator3part0,flatDenominator3part1,jointNumerator3,commonDenominator3,coefficientDenominator9,coefficientNumerator7,coefficientNumerator8,coefficientNumerator9,multiplier3_0,multiplier3_0part0,multiplier3_1,multiplier3_1part0,multiplier3_2,multiplier3_2part0] <;> ring
theorem source_flat (v N Y Z : K) (h : Regular v N Y Z) : originalPrimitive3 v N Y Z = flatValue3 v N Y Z := by
  rw [nested_common v N Y Z h,flatValue3]
  exact (div_eq_div_iff (mul_ne_zero (denominator_ne9 v N Y Z h) (pow_ne_zero 1 (h.nonzero 0))) (flat_denominator_ne v N Y Z h)).mpr (flat_cross v N Y Z)
#print axioms source_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlat03
