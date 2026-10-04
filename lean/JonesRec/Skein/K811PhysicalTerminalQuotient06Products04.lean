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
theorem Fd16_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd16 v N (N^2) Z) ≠ 0 := by
  have he : (Fd16 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd16,Fd16part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd16_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd16 v N (N^2) Z) ≠ 0 := by
  have he : (Sd16 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd16,Sd16part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed16_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed16 v N (N^2) Z) ≠ 0 := by
  have he : (Ed16 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Ed16,Ed16part0,Ed16part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor8,factor9,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Pd16_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd16 v N (N^2) Z) ≠ 0 := by
  have he : (Pd16 v N (N^2) Z) = (-16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd16,Pd16part0,Pd16part1,Pd16part2,Pd16part3,Pd16part4,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor8,factor9,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q16_source (v N Z : K) : K811PhysicalInteriorModel.q15 v N Z = (Fn16 v N (N^2) Z)/(Fd16 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q15,K811PhysicalOffset1Literals.fraction15,K811PhysicalOffset1Literals.numerator15,K811PhysicalOffset1Literals.denominator15,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn16,Fn16part0,Fd16,Fd16part0] <;> ring
theorem s16_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn16 v N (N^2) Z)/(Sd16 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn16 v N (N^2) Z)/(Sd16 v N (N^2) Z)
  congr 1 <;> simp only [Sn16,Sn16part0,Sd16,Sd16part0] <;> ring
theorem En16_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator15 = (En16 v N (N^2) Z) := by
  simp only [originalNumerator15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En16,En16part0] <;> ring
theorem Ed16_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator15 = (Ed16 v N (N^2) Z) := by
  simp only [originalDenominator15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed16,Ed16part0,Ed16part1] <;> ring
theorem product16 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q15 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue15 v N (N^2) Z = (Pn16 v N (N^2) Z)/(Pd16 v N (N^2) Z) := by
  rw [q16_source,s16_source,originalValue15,En16_source,Ed16_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd16_ne v N Z h) (Sd16_ne v N Z h)) (Ed16_ne v N Z h)) (Pd16_ne v N Z h)).mpr
  simp only [Fn16,Fn16part0,Fd16,Fd16part0,Sn16,Sn16part0,Sd16,Sd16part0,En16,En16part0,Ed16,Ed16part0,Ed16part1,Pn16,Pn16part0,Pn16part1,Pn16part2,Pd16,Pd16part0,Pd16part1,Pd16part2,Pd16part3,Pd16part4] <;> ring
#print axioms product16
theorem Fd17_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd17 v N (N^2) Z) ≠ 0 := by
  have he : (Fd17 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd17,Fd17part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
theorem Sd17_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd17 v N (N^2) Z) ≠ 0 := by
  have he : (Sd17 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd17,Sd17part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed17_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed17 v N (N^2) Z) ≠ 0 := by
  have he : (Ed17 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed17,Ed17part0,Ed17part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor8,factor9,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd17_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd17 v N (N^2) Z) ≠ 0 := by
  have he : (Pd17 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2 := by simp only [Pd17,Pd17part0,Pd17part1,Pd17part2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor8,factor9,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14))
theorem q17_source (v N Z : K) : K811PhysicalInteriorModel.q16 v N Z = (Fn17 v N (N^2) Z)/(Fd17 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q16,K811PhysicalOffset1Literals.fraction16,K811PhysicalOffset1Literals.numerator16,K811PhysicalOffset1Literals.denominator16,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn17,Fn17part0,Fd17,Fd17part0] <;> ring
theorem s17_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn17 v N (N^2) Z)/(Sd17 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn17 v N (N^2) Z)/(Sd17 v N (N^2) Z)
  congr 1 <;> simp only [Sn17,Sn17part0,Sd17,Sd17part0] <;> ring
theorem En17_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator23 = (En17 v N (N^2) Z) := by
  simp only [originalNumerator23,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En17,En17part0,En17part1] <;> ring
theorem Ed17_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator23 = (Ed17 v N (N^2) Z) := by
  simp only [originalDenominator23,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed17,Ed17part0,Ed17part1] <;> ring
theorem product17 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q16 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue23 v N (N^2) Z = (Pn17 v N (N^2) Z)/(Pd17 v N (N^2) Z) := by
  rw [q17_source,s17_source,originalValue23,En17_source,Ed17_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd17_ne v N Z h) (Sd17_ne v N Z h)) (Ed17_ne v N Z h)) (Pd17_ne v N Z h)).mpr
  simp only [Fn17,Fn17part0,Fd17,Fd17part0,Sn17,Sn17part0,Sd17,Sd17part0,En17,En17part0,En17part1,Ed17,Ed17part0,Ed17part1,Pn17,Pn17part0,Pn17part1,Pn17part2,Pn17part3,Pd17,Pd17part0,Pd17part1,Pd17part2] <;> ring
#print axioms product17
theorem Fd18_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd18 v N (N^2) Z) ≠ 0 := by
  have he : (Fd18 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Fd18,Fd18part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Sd18_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd18 v N (N^2) Z) ≠ 0 := by
  have he : (Sd18 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd18,Sd18part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed18_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed18 v N (N^2) Z) ≠ 0 := by
  have he : (Ed18 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed18,Ed18part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd18_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd18 v N (N^2) Z) ≠ 0 := by
  have he : (Pd18 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd18,Pd18part0,Pd18part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor9,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q18_source (v N Z : K) : K811PhysicalInteriorModel.q17 v N Z = (Fn18 v N (N^2) Z)/(Fd18 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q17,K811PhysicalOffset1Literals.fraction17,K811PhysicalOffset1Literals.numerator17,K811PhysicalOffset1Literals.denominator17,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn18,Fn18part0,Fn18part1,Fd18,Fd18part0] <;> ring
theorem s18_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn18 v N (N^2) Z)/(Sd18 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn18 v N (N^2) Z)/(Sd18 v N (N^2) Z)
  congr 1 <;> simp only [Sn18,Sn18part0,Sd18,Sd18part0] <;> ring
theorem En18_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator31 = (En18 v N (N^2) Z) := by
  simp only [originalNumerator31,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En18,En18part0] <;> ring
theorem Ed18_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator31 = (Ed18 v N (N^2) Z) := by
  simp only [originalDenominator31,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed18,Ed18part0] <;> ring
theorem product18 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q17 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue31 v N (N^2) Z = (Pn18 v N (N^2) Z)/(Pd18 v N (N^2) Z) := by
  rw [q18_source,s18_source,originalValue31,En18_source,Ed18_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd18_ne v N Z h) (Sd18_ne v N Z h)) (Ed18_ne v N Z h)) (Pd18_ne v N Z h)).mpr
  simp only [Fn18,Fn18part0,Fn18part1,Fd18,Fd18part0,Sn18,Sn18part0,Sd18,Sd18part0,En18,En18part0,Ed18,Ed18part0,Pn18,Pn18part0,Pn18part1,Pn18part2,Pn18part3,Pd18,Pd18part0,Pd18part1] <;> ring
#print axioms product18
theorem Fd19_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd19 v N (N^2) Z) ≠ 0 := by
  have he : (Fd19 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Fd19,Fd19part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Sd19_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd19 v N (N^2) Z) ≠ 0 := by
  have he : (Sd19 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd19,Sd19part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed19_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed19 v N (N^2) Z) ≠ 0 := by
  have he : (Ed19 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed19,Ed19part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd19_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd19 v N (N^2) Z) ≠ 0 := by
  have he : (Pd19 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Pd19,Pd19part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem q19_source (v N Z : K) : K811PhysicalInteriorModel.q18 v N Z = (Fn19 v N (N^2) Z)/(Fd19 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q18,K811PhysicalOffset1Literals.fraction18,K811PhysicalOffset1Literals.numerator18,K811PhysicalOffset1Literals.denominator18,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn19,Fn19part0,Fn19part1,Fd19,Fd19part0] <;> ring
theorem s19_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn19 v N (N^2) Z)/(Sd19 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn19 v N (N^2) Z)/(Sd19 v N (N^2) Z)
  congr 1 <;> simp only [Sn19,Sn19part0,Sd19,Sd19part0] <;> ring
theorem En19_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator11 = (En19 v N (N^2) Z) := by
  simp only [originalNumerator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En19,En19part0] <;> ring
theorem Ed19_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator11 = (Ed19 v N (N^2) Z) := by
  simp only [originalDenominator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed19,Ed19part0] <;> ring
theorem product19 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q18 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue11 v N (N^2) Z = (Pn19 v N (N^2) Z)/(Pd19 v N (N^2) Z) := by
  rw [q19_source,s19_source,originalValue11,En19_source,Ed19_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd19_ne v N Z h) (Sd19_ne v N Z h)) (Ed19_ne v N Z h)) (Pd19_ne v N Z h)).mpr
  simp only [Fn19,Fn19part0,Fn19part1,Fd19,Fd19part0,Sn19,Sn19part0,Sd19,Sd19part0,En19,En19part0,Ed19,Ed19part0,Pn19,Pn19part0,Pd19,Pd19part0] <;> ring
#print axioms product19

end
end JonesRec.Skein.K811PhysicalTerminalQuotient06
