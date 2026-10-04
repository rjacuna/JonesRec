import JonesRec.Skein.K811PhysicalTerminalOldFlux07Data
namespace JonesRec.Skein.K811PhysicalTerminalOldFlux07
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem Fd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Fd5 v N (N^2) Z) ≠ 0 := by
  change flatDenominator4 v N (N^2) Z ≠ 0
  exact K811PhysicalOriginalFFlat04.flat_denominator_ne v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h)
theorem Ed5_ne (v N Z : K) (h : UpperRegular v N Z) : (Ed5 v N (N^2) Z) ≠ 0 := by
  have he : (Ed5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Ed5,Ed5part0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor9,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Pd5_ne (v N Z : K) (h : UpperRegular v N Z) : (Pd5 v N (N^2) Z) ≠ 0 := by
  have he : (Pd5 v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^12*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [Pd5,Pd5part0,Pd5part1,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor9,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 12 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem Fn5_source (v N Z : K) : flatNumerator4 v N (N^2) Z = (Fn5 v N (N^2) Z) := by
  rfl
theorem Fd5_source (v N Z : K) : flatDenominator4 v N (N^2) Z = (Fd5 v N (N^2) Z) := by
  rfl
theorem En5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalNumerator38 = (En5 v N (N^2) Z) := by
  simp only [originalNumerator38,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,En5,En5part0] <;> ring
theorem Ed5_source (v N Z : K) : Recon.PolynomialCircuit.eval ![v,N,N^2,Z] originalDenominator38 = (Ed5 v N (N^2) Z) := by
  simp only [originalDenominator38,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Ed5,Ed5part0] <;> ring
theorem product5 (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveData811.originalPrimitive4 v N (N^2) Z * originalValue38 v N (N^2) Z = (Pn5 v N (N^2) Z)/(Pd5 v N (N^2) Z) := by
  rw [K811PhysicalOriginalFFlat04.source_flat v N (N^2) Z (K811PhysicalTerminalOriginalDomain.original_regular v N Z h),flatValue4,originalValue38,Fn5_source,Fd5_source,En5_source,Ed5_source,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (Fd5_ne v N Z h) (Ed5_ne v N Z h)) (Pd5_ne v N Z h)).mpr
  simp only [Fn5,Fn5part0,Fd5,Fd5part0,En5,En5part0,Ed5,Ed5part0,Pn5,Pn5part0,Pn5part1,Pd5,Pd5part0,Pd5part1] <;> ring
#print axioms product5

end
end JonesRec.Skein.K811PhysicalTerminalOldFlux07
