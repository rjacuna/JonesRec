import JonesRec.Skein.K811PhysicalTerminalOldFlux11Data
namespace JonesRec.Skein.K811PhysicalTerminalOldFlux11
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem Fd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd6 v N (N^2) Z) ≠ 0 := by
  change flatDenominator11 v N (N^2) Z ≠ 0
  exact K811PhysicalOriginalFFlat11.flat_denominator_ne v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h)
theorem Ed6_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed6 v N (N^2) Z) ≠ 0 := by
  have he : (Ed6 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor16)^1 := by simp only [Ed6,Ed6part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor2,factor3,factor9,factor15,factor16] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15)) (pow_ne_zero 1 h.f16))
theorem Pd6_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd6 v N (N^2) Z) ≠ 0 := by
  have he : (Pd6 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd6,Pd6part0,Pd6part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor4,factor6,factor7,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem Fn6_source (v N Z : K) : flatNumerator11 v N (N^2) Z = (Fn6 v N (N^2) Z) := by
  rfl
theorem Fd6_source (v N Z : K) : flatDenominator11 v N (N^2) Z = (Fd6 v N (N^2) Z) := by
  rfl
theorem En6_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator50 = (En6 v N (N^2) Z) := by
  simp only [originalNumerator50,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En6,En6part0] <;> ring
theorem Ed6_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator50 = (Ed6 v N (N^2) Z) := by
  simp only [originalDenominator50,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed6,Ed6part0] <;> ring
theorem product6 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive11 v N (N^2) Z * originalValue50 v N (N^2) Z = (Pn6 v N (N^2) Z)/(Pd6 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat11.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue11,originalValue50,Fn6_source,Fd6_source,En6_source,Ed6_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd6_ne v N Z h) (Ed6_ne v N Z h)) (Pd6_ne v N Z h)).mpr
  simp only [Fn6,Fn6part0,Fn6part1,Fd6,Fd6part0,En6,En6part0,Ed6,Ed6part0,Pn6,Pn6part0,Pd6,Pd6part0,Pd6part1] <;> ring
#print axioms product6

end
end JonesRec.Skein.K811PhysicalTerminalOldFlux11
