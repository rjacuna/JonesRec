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
theorem Fd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd4 v N (N^2) Z) ≠ 0 := by
  have he : (Fd4 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd4,Fd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd4 v N (N^2) Z) ≠ 0 := by
  have he : (Sd4 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd4,Sd4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed4_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed4 v N (N^2) Z) ≠ 0 := by
  have he : (Ed4 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Ed4,Ed4part0,Ed4part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor8,factor9,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Pd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd4 v N (N^2) Z) ≠ 0 := by
  have he : (Pd4 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd4,Pd4part0,Pd4part1,Pd4part2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor8,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem q4_source (v N Z : K) : K811PhysicalInteriorModel.q2 v N Z = (Fn4 v N (N^2) Z)/(Fd4 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q2,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn4,Fn4part0,Fd4,Fd4part0] <;> ring
theorem s4_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn4 v N (N^2) Z)/(Sd4 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn4 v N (N^2) Z)/(Sd4 v N (N^2) Z)
  congr 1 <;> simp only [Sn4,Sn4part0,Sd4,Sd4part0] <;> ring
theorem En4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator15 = (En4 v N (N^2) Z) := by
  simp only [originalNumerator15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En4,En4part0] <;> ring
theorem Ed4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator15 = (Ed4 v N (N^2) Z) := by
  simp only [originalDenominator15,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed4,Ed4part0,Ed4part1] <;> ring
theorem product4 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q2 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue15 v N (N^2) Z = (Pn4 v N (N^2) Z)/(Pd4 v N (N^2) Z) := by
  rw [q4_source,s4_source,originalValue15,En4_source,Ed4_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd4_ne v N Z h) (Sd4_ne v N Z h)) (Ed4_ne v N Z h)) (Pd4_ne v N Z h)).mpr
  simp only [Fn4,Fn4part0,Fd4,Fd4part0,Sn4,Sn4part0,Sd4,Sd4part0,En4,En4part0,Ed4,Ed4part0,Ed4part1,Pn4,Pn4part0,Pn4part1,Pn4part2,Pd4,Pd4part0,Pd4part1,Pd4part2] <;> ring
#print axioms product4
theorem Fd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd5 v N (N^2) Z) ≠ 0 := by
  have he : (Fd5 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd5,Fd5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 12 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd5 v N (N^2) Z) ≠ 0 := by
  have he : (Sd5 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd5,Sd5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed5_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed5 v N (N^2) Z) ≠ 0 := by
  have he : (Ed5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed5,Ed5part0,Ed5part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor8,factor9,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd5 v N (N^2) Z) ≠ 0 := by
  have he : (Pd5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd5,Pd5part0,Pd5part1,Pd5part2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor8,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f15))
theorem q5_source (v N Z : K) : K811PhysicalInteriorModel.q2 v N Z = (Fn5 v N (N^2) Z)/(Fd5 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q2,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn5,Fn5part0,Fd5,Fd5part0] <;> ring
theorem s5_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn5 v N (N^2) Z)/(Sd5 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn5 v N (N^2) Z)/(Sd5 v N (N^2) Z)
  congr 1 <;> simp only [Sn5,Sn5part0,Sd5,Sd5part0] <;> ring
theorem En5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator23 = (En5 v N (N^2) Z) := by
  simp only [originalNumerator23,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En5,En5part0,En5part1] <;> ring
theorem Ed5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator23 = (Ed5 v N (N^2) Z) := by
  simp only [originalDenominator23,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed5,Ed5part0,Ed5part1] <;> ring
theorem product5 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q2 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue23 v N (N^2) Z = (Pn5 v N (N^2) Z)/(Pd5 v N (N^2) Z) := by
  rw [q5_source,s5_source,originalValue23,En5_source,Ed5_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd5_ne v N Z h) (Sd5_ne v N Z h)) (Ed5_ne v N Z h)) (Pd5_ne v N Z h)).mpr
  simp only [Fn5,Fn5part0,Fd5,Fd5part0,Sn5,Sn5part0,Sd5,Sd5part0,En5,En5part0,En5part1,Ed5,Ed5part0,Ed5part1,Pn5,Pn5part0,Pn5part1,Pn5part2,Pd5,Pd5part0,Pd5part1,Pd5part2] <;> ring
#print axioms product5
theorem Fd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd6 v N (N^2) Z) ≠ 0 := by
  have he : (Fd6 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd6,Fd6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd6 v N (N^2) Z) ≠ 0 := by
  have he : (Sd6 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd6,Sd6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed6_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed6 v N (N^2) Z) ≠ 0 := by
  have he : (Ed6 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1 := by simp only [Ed6,Ed6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor1,factor9] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 h.f1)) (pow_ne_zero 1 h.f9))
theorem Pd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd6 v N (N^2) Z) ≠ 0 := by
  have he : (Pd6 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd6,Pd6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q6_source (v N Z : K) : K811PhysicalInteriorModel.q1 v N Z = (Fn6 v N (N^2) Z)/(Fd6 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q1,K811PhysicalOffset1Literals.fraction1,K811PhysicalOffset1Literals.numerator1,K811PhysicalOffset1Literals.denominator1,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn6,Fn6part0,Fd6,Fd6part0] <;> ring
theorem s6_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn6 v N (N^2) Z)/(Sd6 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn6 v N (N^2) Z)/(Sd6 v N (N^2) Z)
  congr 1 <;> simp only [Sn6,Sn6part0,Sd6,Sd6part0] <;> ring
theorem En6_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator28 = (En6 v N (N^2) Z) := by
  simp only [originalNumerator28,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En6,En6part0] <;> ring
theorem Ed6_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator28 = (Ed6 v N (N^2) Z) := by
  simp only [originalDenominator28,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed6,Ed6part0] <;> ring
theorem product6 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q1 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue28 v N (N^2) Z = (Pn6 v N (N^2) Z)/(Pd6 v N (N^2) Z) := by
  rw [q6_source,s6_source,originalValue28,En6_source,Ed6_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd6_ne v N Z h) (Sd6_ne v N Z h)) (Ed6_ne v N Z h)) (Pd6_ne v N Z h)).mpr
  simp only [Fn6,Fn6part0,Fd6,Fd6part0,Sn6,Sn6part0,Sd6,Sd6part0,En6,En6part0,Ed6,Ed6part0,Pn6,Pn6part0,Pd6,Pd6part0] <;> ring
#print axioms product6
theorem Fd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd7 v N (N^2) Z) ≠ 0 := by
  have he : (Fd7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd7,Fd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd7 v N (N^2) Z) ≠ 0 := by
  have he : (Sd7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Sd7,Sd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Ed7_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed7 v N (N^2) Z) ≠ 0 := by
  have he : (Ed7 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed7,Ed7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd7 v N (N^2) Z) ≠ 0 := by
  have he : (Pd7 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd7,Pd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem q7_source (v N Z : K) : K811PhysicalInteriorModel.q1 v N Z = (Fn7 v N (N^2) Z)/(Fd7 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q1,K811PhysicalOffset1Literals.fraction1,K811PhysicalOffset1Literals.numerator1,K811PhysicalOffset1Literals.denominator1,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn7,Fn7part0,Fd7,Fd7part0] <;> ring
theorem s7_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1 = (Sn7 v N (N^2) Z)/(Sd7 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4*N^2/(v^4*N^2*N^2-1) = (Sn7 v N (N^2) Z)/(Sd7 v N (N^2) Z)
  congr 1 <;> simp only [Sn7,Sn7part0,Sd7,Sd7part0] <;> ring
theorem En7_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator31 = (En7 v N (N^2) Z) := by
  simp only [originalNumerator31,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En7,En7part0] <;> ring
theorem Ed7_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator31 = (Ed7 v N (N^2) Z) := by
  simp only [originalDenominator31,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed7,Ed7part0] <;> ring
theorem product7 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q1 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 1) * originalValue31 v N (N^2) Z = (Pn7 v N (N^2) Z)/(Pd7 v N (N^2) Z) := by
  rw [q7_source,s7_source,originalValue31,En7_source,Ed7_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd7_ne v N Z h) (Sd7_ne v N Z h)) (Ed7_ne v N Z h)) (Pd7_ne v N Z h)).mpr
  simp only [Fn7,Fn7part0,Fd7,Fd7part0,Sn7,Sn7part0,Sd7,Sd7part0,En7,En7part0,Ed7,Ed7part0,Pn7,Pn7part0,Pn7part1,Pd7,Pd7part0] <;> ring
#print axioms product7

end
end JonesRec.Skein.K811PhysicalTerminalQuotient06
