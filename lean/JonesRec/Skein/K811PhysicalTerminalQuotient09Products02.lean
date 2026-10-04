import JonesRec.Skein.K811PhysicalTerminalQuotient09Data
namespace JonesRec.Skein.K811PhysicalTerminalQuotient09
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
  have he : (Fd8 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1 := by simp only [Fd8,Fd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5))
theorem Sd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd8 v N (N^2) Z) ≠ 0 := by
  have he : (Sd8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd8,Sd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed8_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed8 v N (N^2) Z) ≠ 0 := by
  have he : (Ed8 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Ed8,Ed8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Pd8_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd8 v N (N^2) Z) ≠ 0 := by
  have he : (Pd8 v N (N^2) Z) = (16 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Pd8,Pd8part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (16 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem q8_source (v N Z : K) : K811PhysicalInteriorModel.q15 v N Z = (Fn8 v N (N^2) Z)/(Fd8 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q15,K811PhysicalOffset1Literals.fraction15,K811PhysicalOffset1Literals.numerator15,K811PhysicalOffset1Literals.denominator15,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn8,Fn8part0,Fd8,Fd8part0] <;> ring
theorem s8_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn8 v N (N^2) Z)/(Sd8 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn8 v N (N^2) Z)/(Sd8 v N (N^2) Z)
  congr 1 <;> simp only [Sn8,Sn8part0,Sd8,Sd8part0] <;> ring
theorem En8_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator36 = (En8 v N (N^2) Z) := by
  simp only [originalNumerator36,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En8,En8part0] <;> ring
theorem Ed8_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator36 = (Ed8 v N (N^2) Z) := by
  simp only [originalDenominator36,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed8,Ed8part0] <;> ring
theorem product8 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q15 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue36 v N (N^2) Z = (Pn8 v N (N^2) Z)/(Pd8 v N (N^2) Z) := by
  rw [q8_source,s8_source,originalValue36,En8_source,Ed8_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd8_ne v N Z h) (Sd8_ne v N Z h)) (Ed8_ne v N Z h)) (Pd8_ne v N Z h)).mpr
  simp only [Fn8,Fn8part0,Fd8,Fd8part0,Sn8,Sn8part0,Sd8,Sd8part0,En8,En8part0,Ed8,Ed8part0,Pn8,Pn8part0,Pd8,Pd8part0] <;> ring
#print axioms product8
theorem Fd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd9 v N (N^2) Z) ≠ 0 := by
  have he : (Fd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^18*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1 := by simp only [Fd9,Fd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 18 h.f1)) (pow_ne_zero 1 h.f4))
theorem Sd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd9 v N (N^2) Z) ≠ 0 := by
  have he : (Sd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd9,Sd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed9_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed9 v N (N^2) Z) ≠ 0 := by
  have he : (Ed9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed9,Ed9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd9_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd9 v N (N^2) Z) ≠ 0 := by
  have he : (Pd9 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd9,Pd9part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem q9_source (v N Z : K) : K811PhysicalInteriorModel.q16 v N Z = (Fn9 v N (N^2) Z)/(Fd9 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q16,K811PhysicalOffset1Literals.fraction16,K811PhysicalOffset1Literals.numerator16,K811PhysicalOffset1Literals.denominator16,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn9,Fn9part0,Fd9,Fd9part0] <;> ring
theorem s9_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn9 v N (N^2) Z)/(Sd9 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn9 v N (N^2) Z)/(Sd9 v N (N^2) Z)
  congr 1 <;> simp only [Sn9,Sn9part0,Sd9,Sd9part0] <;> ring
theorem En9_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator41 = (En9 v N (N^2) Z) := by
  simp only [originalNumerator41,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En9,En9part0] <;> ring
theorem Ed9_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator41 = (Ed9 v N (N^2) Z) := by
  simp only [originalDenominator41,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed9,Ed9part0] <;> ring
theorem product9 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q16 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue41 v N (N^2) Z = (Pn9 v N (N^2) Z)/(Pd9 v N (N^2) Z) := by
  rw [q9_source,s9_source,originalValue41,En9_source,Ed9_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd9_ne v N Z h) (Sd9_ne v N Z h)) (Ed9_ne v N Z h)) (Pd9_ne v N Z h)).mpr
  simp only [Fn9,Fn9part0,Fd9,Fd9part0,Sn9,Sn9part0,Sd9,Sd9part0,En9,En9part0,Ed9,Ed9part0,Pn9,Pn9part0,Pd9,Pd9part0] <;> ring
#print axioms product9

end
end JonesRec.Skein.K811PhysicalTerminalQuotient09
