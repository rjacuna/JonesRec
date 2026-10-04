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
theorem Fd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd7 v N (N^2) Z) ≠ 0 := by
  change flatDenominator12 v N (N^2) Z ≠ 0
  exact K811PhysicalOriginalFFlat12.flat_denominator_ne v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h)
theorem Ed7_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed7 v N (N^2) Z) ≠ 0 := by
  have he : (Ed7 v N (N^2) Z) = (1 : K) := by simp only [Ed7,Ed7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem Pd7_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd7 v N (N^2) Z) ≠ 0 := by
  have he : (Pd7 v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1 := by simp only [Pd7,Pd7part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 4 h.f0)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7))
theorem Fn7_source (v N Z : K) : flatNumerator12 v N (N^2) Z = (Fn7 v N (N^2) Z) := by
  rfl
theorem Fd7_source (v N Z : K) : flatDenominator12 v N (N^2) Z = (Fd7 v N (N^2) Z) := by
  rfl
theorem En7_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator10 = (En7 v N (N^2) Z) := by
  simp only [originalNumerator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En7,En7part0] <;> ring
theorem Ed7_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator10 = (Ed7 v N (N^2) Z) := by
  simp only [originalDenominator10,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed7,Ed7part0] <;> ring
theorem product7 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive12 v N (N^2) Z * originalValue10 v N (N^2) Z = (Pn7 v N (N^2) Z)/(Pd7 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat12.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue12,originalValue10,Fn7_source,Fd7_source,En7_source,Ed7_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd7_ne v N Z h) (Ed7_ne v N Z h)) (Pd7_ne v N Z h)).mpr
  simp only [Fn7,Fn7part0,Fd7,Fd7part0,En7,En7part0,Ed7,Ed7part0,Pn7,Pn7part0,Pd7,Pd7part0] <;> ring
#print axioms product7

end
end JonesRec.Skein.K811PhysicalTerminalOldFlux11
