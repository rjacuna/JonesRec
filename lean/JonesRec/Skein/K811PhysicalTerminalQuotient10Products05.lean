import JonesRec.Skein.K811PhysicalTerminalQuotient10Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient10
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem Fd20_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd20 v N (N^2) Z) ≠ 0 := by
  have he : (Fd20 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Fd20,Fd20part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Sd20_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd20 v N (N^2) Z) ≠ 0 := by
  have he : (Sd20 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd20,Sd20part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed20_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed20 v N (N^2) Z) ≠ 0 := by
  have he : (Ed20 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed20,Ed20part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15)) (pow_ne_zero 1 h.f16))
theorem Pd20_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd20 v N (N^2) Z) ≠ 0 := by
  have he : (Pd20 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd20,Pd20part0,Pd20part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor1,factor4,factor6,factor7,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f15))
theorem q20_source (v N Z : K) : K811PhysicalInteriorModel.q17 v N Z = (Fn20 v N (N^2) Z)/(Fd20 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q17,K811PhysicalOffset1Literals.fraction17,K811PhysicalOffset1Literals.numerator17,K811PhysicalOffset1Literals.denominator17,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn20,Fn20part0,Fn20part1,Fd20,Fd20part0] <;> ring
theorem s20_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn20 v N (N^2) Z)/(Sd20 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn20 v N (N^2) Z)/(Sd20 v N (N^2) Z)
  congr 1 <;> simp only [Sn20,Sn20part0,Sd20,Sd20part0] <;> ring
theorem En20_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator32 = (En20 v N (N^2) Z) := by
  simp only [originalNumerator32,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En20,En20part0] <;> ring
theorem Ed20_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator32 = (Ed20 v N (N^2) Z) := by
  simp only [originalDenominator32,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed20,Ed20part0] <;> ring
theorem product20 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q17 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue32 v N (N^2) Z = (Pn20 v N (N^2) Z)/(Pd20 v N (N^2) Z) := by
  rw [q20_source,s20_source,originalValue32,En20_source,Ed20_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd20_ne v N Z h) (Sd20_ne v N Z h)) (Ed20_ne v N Z h)) (Pd20_ne v N Z h)).mpr
  simp only [Fn20,Fn20part0,Fn20part1,Fd20,Fd20part0,Sn20,Sn20part0,Sd20,Sd20part0,En20,En20part0,Ed20,Ed20part0,Pn20,Pn20part0,Pn20part1,Pd20,Pd20part0,Pd20part1] <;> ring
#print axioms product20
theorem Fd21_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd21 v N (N^2) Z) ≠ 0 := by
  have he : (Fd21 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd21,Fd21part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd21_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd21 v N (N^2) Z) ≠ 0 := by
  have he : (Sd21 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd21,Sd21part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed21_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed21 v N (N^2) Z) ≠ 0 := by
  have he : (Ed21 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Ed21,Ed21part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor9,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15))
theorem Pd21_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd21 v N (N^2) Z) ≠ 0 := by
  have he : (Pd21 v N (N^2) Z) = (-16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd21,Pd21part0,Pd21part1,Pd21part2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-16 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f15))
theorem q21_source (v N Z : K) : K811PhysicalInteriorModel.q15 v N Z = (Fn21 v N (N^2) Z)/(Fd21 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q15,K811PhysicalOffset1Literals.fraction15,K811PhysicalOffset1Literals.numerator15,K811PhysicalOffset1Literals.denominator15,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn21,Fn21part0,Fd21,Fd21part0] <;> ring
theorem s21_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn21 v N (N^2) Z)/(Sd21 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn21 v N (N^2) Z)/(Sd21 v N (N^2) Z)
  congr 1 <;> simp only [Sn21,Sn21part0,Sd21,Sd21part0] <;> ring
theorem En21_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator37 = (En21 v N (N^2) Z) := by
  simp only [originalNumerator37,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En21,En21part0] <;> ring
theorem Ed21_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator37 = (Ed21 v N (N^2) Z) := by
  simp only [originalDenominator37,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed21,Ed21part0] <;> ring
theorem product21 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q15 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue37 v N (N^2) Z = (Pn21 v N (N^2) Z)/(Pd21 v N (N^2) Z) := by
  rw [q21_source,s21_source,originalValue37,En21_source,Ed21_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd21_ne v N Z h) (Sd21_ne v N Z h)) (Ed21_ne v N Z h)) (Pd21_ne v N Z h)).mpr
  simp only [Fn21,Fn21part0,Fd21,Fd21part0,Sn21,Sn21part0,Sd21,Sd21part0,En21,En21part0,Ed21,Ed21part0,Pn21,Pn21part0,Pd21,Pd21part0,Pd21part1,Pd21part2] <;> ring
#print axioms product21
theorem Fd22_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd22 v N (N^2) Z) ≠ 0 := by
  have he : (Fd22 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd22,Fd22part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
theorem Sd22_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd22 v N (N^2) Z) ≠ 0 := by
  have he : (Sd22 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd22,Sd22part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed22_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed22 v N (N^2) Z) ≠ 0 := by
  have he : (Ed22 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed22,Ed22part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15)) (pow_ne_zero 1 h.f16))
theorem Pd22_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd22 v N (N^2) Z) ≠ 0 := by
  have he : (Pd22 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd22,Pd22part0,Pd22part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor1,factor4,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 3 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f15))
theorem q22_source (v N Z : K) : K811PhysicalInteriorModel.q16 v N Z = (Fn22 v N (N^2) Z)/(Fd22 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q16,K811PhysicalOffset1Literals.fraction16,K811PhysicalOffset1Literals.numerator16,K811PhysicalOffset1Literals.denominator16,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn22,Fn22part0,Fd22,Fd22part0] <;> ring
theorem s22_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn22 v N (N^2) Z)/(Sd22 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn22 v N (N^2) Z)/(Sd22 v N (N^2) Z)
  congr 1 <;> simp only [Sn22,Sn22part0,Sd22,Sd22part0] <;> ring
theorem En22_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator42 = (En22 v N (N^2) Z) := by
  simp only [originalNumerator42,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En22,En22part0] <;> ring
theorem Ed22_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator42 = (Ed22 v N (N^2) Z) := by
  simp only [originalDenominator42,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed22,Ed22part0] <;> ring
theorem product22 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q16 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue42 v N (N^2) Z = (Pn22 v N (N^2) Z)/(Pd22 v N (N^2) Z) := by
  rw [q22_source,s22_source,originalValue42,En22_source,Ed22_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd22_ne v N Z h) (Sd22_ne v N Z h)) (Ed22_ne v N Z h)) (Pd22_ne v N Z h)).mpr
  simp only [Fn22,Fn22part0,Fd22,Fd22part0,Sn22,Sn22part0,Sd22,Sd22part0,En22,En22part0,Ed22,Ed22part0,Pn22,Pn22part0,Pd22,Pd22part0,Pd22part1] <;> ring
#print axioms product22
theorem Fd23_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd23 v N (N^2) Z) ≠ 0 := by
  have he : (Fd23 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^9*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Fd23,Fd23part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 9 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Sd23_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd23 v N (N^2) Z) ≠ 0 := by
  have he : (Sd23 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd23,Sd23part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed23_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed23 v N (N^2) Z) ≠ 0 := by
  have he : (Ed23 v N (N^2) Z) = (1 : K) := by simp only [Ed23,Ed23part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd23_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd23 v N (N^2) Z) ≠ 0 := by
  have he : (Pd23 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^5*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Pd23,Pd23part0,Pd23part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor6,factor7,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 5 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem q23_source (v N Z : K) : K811PhysicalInteriorModel.q19 v N Z = (Fn23 v N (N^2) Z)/(Fd23 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q19,K811PhysicalOffset1Literals.fraction19,K811PhysicalOffset1Literals.numerator19,K811PhysicalOffset1Literals.denominator19,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn23,Fn23part0,Fd23,Fd23part0] <;> ring
theorem s23_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn23 v N (N^2) Z)/(Sd23 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn23 v N (N^2) Z)/(Sd23 v N (N^2) Z)
  congr 1 <;> simp only [Sn23,Sn23part0,Sd23,Sd23part0] <;> ring
theorem En23_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En23 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En23,En23part0] <;> ring
theorem Ed23_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed23 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed23,Ed23part0] <;> ring
theorem product23 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q19 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue10 v N (N^2) Z = (Pn23 v N (N^2) Z)/(Pd23 v N (N^2) Z) := by
  rw [q23_source,s23_source,originalValue10,En23_source,Ed23_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd23_ne v N Z h) (Sd23_ne v N Z h)) (Ed23_ne v N Z h)) (Pd23_ne v N Z h)).mpr
  simp only [Fn23,Fn23part0,Fd23,Fd23part0,Sn23,Sn23part0,Sd23,Sd23part0,En23,En23part0,Ed23,Ed23part0,Pn23,Pn23part0,Pd23,Pd23part0,Pd23part1] <;> ring
#print axioms product23

end
end JonesRec.Skein.K811PhysicalTerminalQuotient10
