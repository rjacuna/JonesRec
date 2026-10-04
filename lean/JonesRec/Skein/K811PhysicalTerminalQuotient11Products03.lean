import JonesRec.Skein.K811PhysicalTerminalQuotient11Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient11
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem Fd12_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd12 v N (N^2) Z) ≠ 0 := by
  have he : (Fd12 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd12,Fd12part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4))
theorem Sd12_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd12 v N (N^2) Z) ≠ 0 := by
  have he : (Sd12 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd12,Sd12part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed12_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed12 v N (N^2) Z) ≠ 0 := by
  have he : (Ed12 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed12,Ed12part0,Ed12part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor8,factor9,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15)) (pow_ne_zero 1 h.f16))
theorem Pd12_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd12 v N (N^2) Z) ≠ 0 := by
  have he : (Pd12 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd12,Pd12part0,Pd12part1,Pd12part2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor1,factor2,factor3,factor4,factor6,factor7,factor8,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q12_source (v N Z : K) : K811PhysicalInteriorModel.q4 v N Z = (Fn12 v N (N^2) Z)/(Fd12 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q4,K811PhysicalOffset1Literals.fraction4,K811PhysicalOffset1Literals.numerator4,K811PhysicalOffset1Literals.denominator4,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn12,Fn12part0,Fd12,Fd12part0] <;> ring
theorem s12_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn12 v N (N^2) Z)/(Sd12 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn12 v N (N^2) Z)/(Sd12 v N (N^2) Z)
  congr 1 <;> simp only [Sn12,Sn12part0,Sd12,Sd12part0] <;> ring
theorem En12_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator7 = (En12 v N (N^2) Z) := by
  simp only [originalNumerator7,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En12,En12part0] <;> ring
theorem Ed12_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator7 = (Ed12 v N (N^2) Z) := by
  simp only [originalDenominator7,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed12,Ed12part0,Ed12part1] <;> ring
theorem product12 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q4 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue7 v N (N^2) Z = (Pn12 v N (N^2) Z)/(Pd12 v N (N^2) Z) := by
  rw [q12_source,s12_source,originalValue7,En12_source,Ed12_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd12_ne v N Z h) (Sd12_ne v N Z h)) (Ed12_ne v N Z h)) (Pd12_ne v N Z h)).mpr
  simp only [Fn12,Fn12part0,Fd12,Fd12part0,Sn12,Sn12part0,Sd12,Sd12part0,En12,En12part0,Ed12,Ed12part0,Ed12part1,Pn12,Pn12part0,Pn12part1,Pn12part2,Pd12,Pd12part0,Pd12part1,Pd12part2] <;> ring
#print axioms product12
theorem Fd13_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd13 v N (N^2) Z) ≠ 0 := by
  have he : (Fd13 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd13,Fd13part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd13_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd13 v N (N^2) Z) ≠ 0 := by
  have he : (Sd13 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd13,Sd13part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed13_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed13 v N (N^2) Z) ≠ 0 := by
  have he : (Ed13 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Ed13,Ed13part0,Ed13part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor8,factor9,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f6)) (pow_ne_zero 2 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15))
theorem Pd13_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd13 v N (N^2) Z) ≠ 0 := by
  have he : (Pd13 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd13,Pd13part0,Pd13part1,Pd13part2,Pd13part3,Pd13part4,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q13_source (v N Z : K) : K811PhysicalInteriorModel.q7 v N Z = (Fn13 v N (N^2) Z)/(Fd13 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q7,K811PhysicalOffset1Literals.fraction7,K811PhysicalOffset1Literals.numerator7,K811PhysicalOffset1Literals.denominator7,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn13,Fn13part0,Fn13part1,Fd13,Fd13part0] <;> ring
theorem s13_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn13 v N (N^2) Z)/(Sd13 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn13 v N (N^2) Z)/(Sd13 v N (N^2) Z)
  congr 1 <;> simp only [Sn13,Sn13part0,Sd13,Sd13part0] <;> ring
theorem En13_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator16 = (En13 v N (N^2) Z) := by
  simp only [originalNumerator16,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En13,En13part0] <;> ring
theorem Ed13_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator16 = (Ed13 v N (N^2) Z) := by
  simp only [originalDenominator16,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed13,Ed13part0,Ed13part1] <;> ring
theorem product13 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q7 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue16 v N (N^2) Z = (Pn13 v N (N^2) Z)/(Pd13 v N (N^2) Z) := by
  rw [q13_source,s13_source,originalValue16,En13_source,Ed13_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd13_ne v N Z h) (Sd13_ne v N Z h)) (Ed13_ne v N Z h)) (Pd13_ne v N Z h)).mpr
  simp only [Fn13,Fn13part0,Fn13part1,Fd13,Fd13part0,Sn13,Sn13part0,Sd13,Sd13part0,En13,En13part0,Ed13,Ed13part0,Ed13part1,Pn13,Pn13part0,Pn13part1,Pd13,Pd13part0,Pd13part1,Pd13part2,Pd13part3,Pd13part4] <;> ring
#print axioms product13
theorem Fd14_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd14 v N (N^2) Z) ≠ 0 := by
  have he : (Fd14 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Fd14,Fd14part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Sd14_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd14 v N (N^2) Z) ≠ 0 := by
  have he : (Sd14 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd14,Sd14part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed14_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed14 v N (N^2) Z) ≠ 0 := by
  have he : (Ed14 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed14,Ed14part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15)) (pow_ne_zero 1 h.f16))
theorem Pd14_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd14 v N (N^2) Z) ≠ 0 := by
  have he : (Pd14 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd14,Pd14part0,Pd14part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor1,factor2,factor3,factor4,factor6,factor7,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q14_source (v N Z : K) : K811PhysicalInteriorModel.q8 v N Z = (Fn14 v N (N^2) Z)/(Fd14 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q8,K811PhysicalOffset1Literals.fraction8,K811PhysicalOffset1Literals.numerator8,K811PhysicalOffset1Literals.denominator8,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn14,Fn14part0,Fn14part1,Fd14,Fd14part0] <;> ring
theorem s14_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn14 v N (N^2) Z)/(Sd14 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn14 v N (N^2) Z)/(Sd14 v N (N^2) Z)
  congr 1 <;> simp only [Sn14,Sn14part0,Sd14,Sd14part0] <;> ring
theorem En14_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator32 = (En14 v N (N^2) Z) := by
  simp only [originalNumerator32,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En14,En14part0] <;> ring
theorem Ed14_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator32 = (Ed14 v N (N^2) Z) := by
  simp only [originalDenominator32,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed14,Ed14part0] <;> ring
theorem product14 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q8 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue32 v N (N^2) Z = (Pn14 v N (N^2) Z)/(Pd14 v N (N^2) Z) := by
  rw [q14_source,s14_source,originalValue32,En14_source,Ed14_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd14_ne v N Z h) (Sd14_ne v N Z h)) (Ed14_ne v N Z h)) (Pd14_ne v N Z h)).mpr
  simp only [Fn14,Fn14part0,Fn14part1,Fd14,Fd14part0,Sn14,Sn14part0,Sd14,Sd14part0,En14,En14part0,Ed14,Ed14part0,Pn14,Pn14part0,Pn14part1,Pn14part2,Pd14,Pd14part0,Pd14part1] <;> ring
#print axioms product14
theorem Fd15_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd15 v N (N^2) Z) ≠ 0 := by
  have he : (Fd15 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^16*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd15,Fd15part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 16 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd15_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd15 v N (N^2) Z) ≠ 0 := by
  have he : (Sd15 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1 := by simp only [Sd15,Sd15part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12))
theorem Ed15_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed15 v N (N^2) Z) ≠ 0 := by
  have he : (Ed15 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Ed15,Ed15part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor9,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15))
theorem Pd15_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd15 v N (N^2) Z) ≠ 0 := by
  have he : (Pd15 v N (N^2) Z) = (-16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd15,Pd15part0,Pd15part1,Pd15part2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-16 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem q15_source (v N Z : K) : K811PhysicalInteriorModel.q7 v N Z = (Fn15 v N (N^2) Z)/(Fd15 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q7,K811PhysicalOffset1Literals.fraction7,K811PhysicalOffset1Literals.numerator7,K811PhysicalOffset1Literals.denominator7,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn15,Fn15part0,Fn15part1,Fd15,Fd15part0] <;> ring
theorem s15_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2 = (Sn15 v N (N^2) Z)/(Sd15 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^2/(v^2*N^2-1) = (Sn15 v N (N^2) Z)/(Sd15 v N (N^2) Z)
  congr 1 <;> simp only [Sn15,Sn15part0,Sd15,Sd15part0] <;> ring
theorem En15_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator37 = (En15 v N (N^2) Z) := by
  simp only [originalNumerator37,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En15,En15part0] <;> ring
theorem Ed15_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator37 = (Ed15 v N (N^2) Z) := by
  simp only [originalDenominator37,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed15,Ed15part0] <;> ring
theorem product15 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q7 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 2) * originalValue37 v N (N^2) Z = (Pn15 v N (N^2) Z)/(Pd15 v N (N^2) Z) := by
  rw [q15_source,s15_source,originalValue37,En15_source,Ed15_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd15_ne v N Z h) (Sd15_ne v N Z h)) (Ed15_ne v N Z h)) (Pd15_ne v N Z h)).mpr
  simp only [Fn15,Fn15part0,Fn15part1,Fd15,Fd15part0,Sn15,Sn15part0,Sd15,Sd15part0,En15,En15part0,Ed15,Ed15part0,Pn15,Pn15part0,Pn15part1,Pd15,Pd15part0,Pd15part1,Pd15part2] <;> ring
#print axioms product15

end
end JonesRec.Skein.K811PhysicalTerminalQuotient11
