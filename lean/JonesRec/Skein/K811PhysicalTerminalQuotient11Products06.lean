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
theorem Fd24_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd24 v N (N^2) Z) ≠ 0 := by
  have he : (Fd24 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^9*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Fd24,Fd24part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 9 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Sd24_ne (v N Z : K) (h : UpperRegular v N Z) : (Sd24 v N (N^2) Z) ≠ 0 := by
  have he : (Sd24 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Sd24,Sd24part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem Ed24_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed24 v N (N^2) Z) ≠ 0 := by
  have he : (Ed24 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed24,Ed24part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor13,factor14,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f16))
theorem Pd24_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd24 v N (N^2) Z) ≠ 0 := by
  have he : (Pd24 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^2 := by simp only [Pd24,Pd24part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor11,factor12] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 2 h.f11)) (pow_ne_zero 2 h.f12))
theorem q24_source (v N Z : K) : K811PhysicalInteriorModel.q20 v N Z = (Fn24 v N (N^2) Z)/(Fd24 v N (N^2) Z) := by
  simp only [K811PhysicalInteriorModel.q20,K811PhysicalOffset1Literals.fraction20,K811PhysicalOffset1Literals.numerator20,K811PhysicalOffset1Literals.denominator20,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  congr 1 <;> simp only [Fn24,Fn24part0,Fd24,Fd24part0] <;> ring
theorem s24_source (v N Z : K) : Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3 = (Sn24 v N (N^2) Z)/(Sd24 v N (N^2) Z) := by
  simp only [Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator]
  change v^4/(v^4*(N^2)^2-2*v^2*N^2+1) = (Sn24 v N (N^2) Z)/(Sd24 v N (N^2) Z)
  congr 1 <;> simp only [Sn24,Sn24part0,Sd24,Sd24part0] <;> ring
theorem En24_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator11 = (En24 v N (N^2) Z) := by
  simp only [originalNumerator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En24,En24part0] <;> ring
theorem Ed24_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator11 = (Ed24 v N (N^2) Z) := by
  simp only [originalDenominator11,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed24,Ed24part0] <;> ring
theorem product24 (v N Z : K) (h : UpperRegular v N Z) : (K811PhysicalInteriorModel.q20 v N Z * Holonomic.ThirdSourceMoments811.literalShape v N (N^2) 3) * originalValue11 v N (N^2) Z = (Pn24 v N (N^2) Z)/(Pd24 v N (N^2) Z) := by
  rw [q24_source,s24_source,originalValue11,En24_source,Ed24_source,div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (Fd24_ne v N Z h) (Sd24_ne v N Z h)) (Ed24_ne v N Z h)) (Pd24_ne v N Z h)).mpr
  simp only [Fn24,Fn24part0,Fd24,Fd24part0,Sn24,Sn24part0,Sd24,Sd24part0,En24,En24part0,Ed24,Ed24part0,Pn24,Pn24part0,Pd24,Pd24part0] <;> ring
#print axioms product24

end
end JonesRec.Skein.K811PhysicalTerminalQuotient11
