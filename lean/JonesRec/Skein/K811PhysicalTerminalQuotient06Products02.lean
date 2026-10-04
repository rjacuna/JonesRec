import JonesRec.Skein.K811PhysicalTerminalQuotient06Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient06
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem Fd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd8 v N (N^2) Z) ≠ 0 := by
  have he : (Fd8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd8,Fd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd8 v N (N^2) Z) ≠ 0 := by
  have he : (Sd8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd8,Sd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed8_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed8 v N (N^2) Z) ≠ 0 := by
  have he : (Ed8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Ed8,Ed8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Pd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd8 v N (N^2) Z) ≠ 0 := by
  have he : (Pd8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd8,Pd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem q8_source (v N Z : K) : K811PhysicalInteriorModel.q2 v N Z = (Fn8 v N (N^2) Z)/(Fd8 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q2,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn8,Fn8part0,Fd8,Fd8part0] <;> ring
theorem s8_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn8 v N (N^2) Z)/(Sd8 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn8 v N (N^2) Z)/(Sd8 v N (N^2) Z)
  congr 1 <;> simp only [Sn8,Sn8part0,Sd8,Sd8part0] <;> ring
theorem En8_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator35 = (En8 v N (N^2) Z) := by
  simp only [originalNumerator35,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En8,En8part0] <;> ring
theorem Ed8_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator35 = (Ed8 v N (N^2) Z) := by
  simp only [originalDenominator35,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed8,Ed8part0] <;> ring
theorem product8 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q2 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue35 v N (N^2) Z = (Pn8 v N (N^2) Z)/(Pd8 v N (N^2) Z) := by
  rw [q8_source,s8_source,originalValue35,En8_source,Ed8_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd8_ne v N Z h) (Sd8_ne v N Z h)) (Ed8_ne v N Z h)) (Pd8_ne v N Z h)).mpr
  simp only [Fn8,Fn8part0,Fd8,Fd8part0,Sn8,Sn8part0,Sd8,Sd8part0,En8,En8part0,Ed8,Ed8part0,Pn8,Pn8part0,Pn8part1,Pd8,Pd8part0] <;> ring
#print axioms product8
theorem Fd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd9 v N (N^2) Z) ≠ 0 := by
  have he : (Fd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd9,Fd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd9 v N (N^2) Z) ≠ 0 := by
  have he : (Sd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd9,Sd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed9_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed9 v N (N^2) Z) ≠ 0 := by
  have he : (Ed9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed9,Ed9part0,Ed9part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd9 v N (N^2) Z) ≠ 0 := by
  have he : (Pd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd9,Pd9part0,Pd9part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f15))
theorem q9_source (v N Z : K) : K811PhysicalInteriorModel.q2 v N Z = (Fn9 v N (N^2) Z)/(Fd9 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q2,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn9,Fn9part0,Fd9,Fd9part0] <;> ring
theorem s9_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn9 v N (N^2) Z)/(Sd9 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn9 v N (N^2) Z)/(Sd9 v N (N^2) Z)
  congr 1 <;> simp only [Sn9,Sn9part0,Sd9,Sd9part0] <;> ring
theorem En9_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator40 = (En9 v N (N^2) Z) := by
  simp only [originalNumerator40,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En9,En9part0] <;> ring
theorem Ed9_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator40 = (Ed9 v N (N^2) Z) := by
  simp only [originalDenominator40,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed9,Ed9part0,Ed9part1] <;> ring
theorem product9 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q2 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue40 v N (N^2) Z = (Pn9 v N (N^2) Z)/(Pd9 v N (N^2) Z) := by
  rw [q9_source,s9_source,originalValue40,En9_source,Ed9_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd9_ne v N Z h) (Sd9_ne v N Z h)) (Ed9_ne v N Z h)) (Pd9_ne v N Z h)).mpr
  simp only [Fn9,Fn9part0,Fd9,Fd9part0,Sn9,Sn9part0,Sd9,Sd9part0,En9,En9part0,Ed9,Ed9part0,Ed9part1,Pn9,Pn9part0,Pn9part1,Pd9,Pd9part0,Pd9part1] <;> ring
#print axioms product9
theorem Fd10_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd10 v N (N^2) Z) ≠ 0 := by
  have he : (Fd10 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd10,Fd10part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd10_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd10 v N (N^2) Z) ≠ 0 := by
  have he : (Sd10 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd10,Sd10part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed10_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed10 v N (N^2) Z) ≠ 0 := by
  have he : (Ed10 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed10,Ed10part0,Ed10part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor8,factor9,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd10_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd10 v N (N^2) Z) ≠ 0 := by
  have he : (Pd10 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd10,Pd10part0,Pd10part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor8,factor9,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q10_source (v N Z : K) : K811PhysicalInteriorModel.q4 v N Z = (Fn10 v N (N^2) Z)/(Fd10 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q4,K811PhysicalOffset1Literals.fraction4,K811PhysicalOffset1Literals.numerator4,K811PhysicalOffset1Literals.denominator4,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn10,Fn10part0,Fd10,Fd10part0] <;> ring
theorem s10_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn10 v N (N^2) Z)/(Sd10 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn10 v N (N^2) Z)/(Sd10 v N (N^2) Z)
  congr 1 <;> simp only [Sn10,Sn10part0,Sd10,Sd10part0] <;> ring
theorem En10_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator6 = (En10 v N (N^2) Z) := by
  simp only [originalNumerator6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En10,En10part0,En10part1] <;> ring
theorem Ed10_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator6 = (Ed10 v N (N^2) Z) := by
  simp only [originalDenominator6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed10,Ed10part0,Ed10part1] <;> ring
theorem product10 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q4 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue6 v N (N^2) Z = (Pn10 v N (N^2) Z)/(Pd10 v N (N^2) Z) := by
  rw [q10_source,s10_source,originalValue6,En10_source,Ed10_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd10_ne v N Z h) (Sd10_ne v N Z h)) (Ed10_ne v N Z h)) (Pd10_ne v N Z h)).mpr
  simp only [Fn10,Fn10part0,Fd10,Fd10part0,Sn10,Sn10part0,Sd10,Sd10part0,En10,En10part0,En10part1,Ed10,Ed10part0,Ed10part1,Pn10,Pn10part0,Pn10part1,Pn10part2,Pd10,Pd10part0,Pd10part1] <;> ring
#print axioms product10
theorem Fd11_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd11 v N (N^2) Z) ≠ 0 := by
  have he : (Fd11 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd11,Fd11part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd11_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd11 v N (N^2) Z) ≠ 0 := by
  have he : (Sd11 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd11,Sd11part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed11_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed11 v N (N^2) Z) ≠ 0 := by
  have he : (Ed11 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Ed11,Ed11part0,Ed11part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor8,factor9,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Pd11_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd11 v N (N^2) Z) ≠ 0 := by
  have he : (Pd11 v N (N^2) Z) = (-16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd11,Pd11part0,Pd11part1,Pd11part2,Pd11part3,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor8,factor9,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q11_source (v N Z : K) : K811PhysicalInteriorModel.q7 v N Z = (Fn11 v N (N^2) Z)/(Fd11 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q7,K811PhysicalOffset1Literals.fraction7,K811PhysicalOffset1Literals.numerator7,K811PhysicalOffset1Literals.denominator7,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn11,Fn11part0,Fn11part1,Fd11,Fd11part0] <;> ring
theorem s11_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn11 v N (N^2) Z)/(Sd11 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn11 v N (N^2) Z)/(Sd11 v N (N^2) Z)
  congr 1 <;> simp only [Sn11,Sn11part0,Sd11,Sd11part0] <;> ring
theorem En11_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator15 = (En11 v N (N^2) Z) := by
  simp only [originalNumerator15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En11,En11part0] <;> ring
theorem Ed11_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator15 = (Ed11 v N (N^2) Z) := by
  simp only [originalDenominator15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed11,Ed11part0,Ed11part1] <;> ring
theorem product11 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q7 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue15 v N (N^2) Z = (Pn11 v N (N^2) Z)/(Pd11 v N (N^2) Z) := by
  rw [q11_source,s11_source,originalValue15,En11_source,Ed11_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd11_ne v N Z h) (Sd11_ne v N Z h)) (Ed11_ne v N Z h)) (Pd11_ne v N Z h)).mpr
  simp only [Fn11,Fn11part0,Fn11part1,Fd11,Fd11part0,Sn11,Sn11part0,Sd11,Sd11part0,En11,En11part0,Ed11,Ed11part0,Ed11part1,Pn11,Pn11part0,Pn11part1,Pn11part2,Pn11part3,Pd11,Pd11part0,Pd11part1,Pd11part2,Pd11part3] <;> ring
#print axioms product11

end
end JonesRec.Skein.K811PhysicalTerminalQuotient06
