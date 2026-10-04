import JonesRec.Skein.K811PhysicalTerminalOldFlux10Data
namespace JonesRec.Skein.K811PhysicalTerminalOldFlux10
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
  change flatDenominator4 v N (N^2) Z ≠ 0
  exact K811PhysicalOriginalFFlat04.flat_denominator_ne v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h)
theorem Ed4_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed4 v N (N^2) Z) ≠ 0 := by
  have he : (Ed4 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Ed4,Ed4part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor6,factor7,factor9,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15))
theorem Pd4_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd4 v N (N^2) Z) ≠ 0 := by
  have he : (Pd4 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [Pd4,Pd4part0,Pd4part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor9,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 2 h.f0)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f15))
theorem Fn4_source (v N Z : K) : flatNumerator4 v N (N^2) Z = (Fn4 v N (N^2) Z) := by
  rfl
theorem Fd4_source (v N Z : K) : flatDenominator4 v N (N^2) Z = (Fd4 v N (N^2) Z) := by
  rfl
theorem En4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator37 = (En4 v N (N^2) Z) := by
  simp only [originalNumerator37,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En4,En4part0] <;> ring
theorem Ed4_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator37 = (Ed4 v N (N^2) Z) := by
  simp only [originalDenominator37,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed4,Ed4part0] <;> ring
theorem product4 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive4 v N (N^2) Z * originalValue37 v N (N^2) Z = (Pn4 v N (N^2) Z)/(Pd4 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat04.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue4,originalValue37,Fn4_source,Fd4_source,En4_source,Ed4_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd4_ne v N Z h) (Ed4_ne v N Z h)) (Pd4_ne v N Z h)).mpr
  simp only [Fn4,Fn4part0,Fd4,Fd4part0,En4,En4part0,Ed4,Ed4part0,Pn4,Pn4part0,Pd4,Pd4part0,Pd4part1] <;> ring
#print axioms product4

end
end JonesRec.Skein.K811PhysicalTerminalOldFlux10
