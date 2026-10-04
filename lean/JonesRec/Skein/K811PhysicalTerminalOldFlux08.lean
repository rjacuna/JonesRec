import JonesRec.Skein.K811PhysicalTerminalOldFlux08Data
import JonesRec.Skein.K811PhysicalTerminalOldFlux08Products00
import JonesRec.Skein.K811PhysicalTerminalOldFlux08Products01
import JonesRec.Skein.K811PhysicalTerminalOldFlux08Products02
import JonesRec.Skein.K811PhysicalTerminalOldFlux08Products03
import JonesRec.Skein.K811PhysicalTerminalOldFlux08Products04
namespace JonesRec.Skein.K811PhysicalTerminalOldFlux08
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem commonD_ne (v N Z : K) (h : UpperRegular v N Z) : (commonD v N (N^2) Z) ≠ 0 := by
  have he : (commonD v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1 := by simp only [commonD,commonDpart0,commonDpart1,commonDpart2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor11,factor12,factor13,factor14] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 8 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14))
theorem clearing0 (v N Z : K) : (Pd0 v N (N^2) Z)*(multiplier0 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd0,Pd0part0,multiplier0,multiplier0part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing1 (v N Z : K) : (Pd1 v N (N^2) Z)*(multiplier1 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd1,Pd1part0,Pd1part1,Pd1part2,multiplier1,multiplier1part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing2 (v N Z : K) : (Pd2 v N (N^2) Z)*(multiplier2 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd2,Pd2part0,multiplier2,multiplier2part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing3 (v N Z : K) : (Pd3 v N (N^2) Z)*(multiplier3 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd3,Pd3part0,Pd3part1,multiplier3,multiplier3part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem clearing4 (v N Z : K) : (Pd4 v N (N^2) Z)*(multiplier4 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd4,Pd4part0,multiplier4,multiplier4part0,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (1 : K) := by simp only [targetD,targetDpart0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem target_clearing (v N Z : K) : (targetD v N (N^2) Z)*(targetMultiplier v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [targetD,targetDpart0,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,targetMultiplierpart2,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse08.old_fluxSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse08.old_fluxSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h,product4 v N Z h]
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (Pn0 v N (N^2) Z) (Pd0 v N (N^2) Z) (multiplier0 v N (N^2) Z) (commonD v N (N^2) Z) (Pd0_ne v N Z h) (commonD_ne v N Z h) (clearing0 v N Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (Pn1 v N (N^2) Z) (Pd1 v N (N^2) Z) (multiplier1 v N (N^2) Z) (commonD v N (N^2) Z) (Pd1_ne v N Z h) (commonD_ne v N Z h) (clearing1 v N Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (Pn2 v N (N^2) Z) (Pd2 v N (N^2) Z) (multiplier2 v N (N^2) Z) (commonD v N (N^2) Z) (Pd2_ne v N Z h) (commonD_ne v N Z h) (clearing2 v N Z)
  have e3 := Holonomic.FirstFluxCommonDenominator.fraction (Pn3 v N (N^2) Z) (Pd3 v N (N^2) Z) (multiplier3 v N (N^2) Z) (commonD v N (N^2) Z) (Pd3_ne v N Z h) (commonD_ne v N Z h) (clearing3 v N Z)
  have e4 := Holonomic.FirstFluxCommonDenominator.fraction (Pn4 v N (N^2) Z) (Pd4 v N (N^2) Z) (multiplier4 v N (N^2) Z) (commonD v N (N^2) Z) (Pd4_ne v N Z h) (commonD_ne v N Z h) (clearing4 v N Z)
  rw [e0,e1,e2,e3,e4]
  simp only [← add_div]
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  rw [et]
  congr 1
  simp only [targetN,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,targetMultiplierpart2,Pn0,Pn0part0,multiplier0,multiplier0part0,Pn1,Pn1part0,Pn1part1,Pn1part2,Pn1part3,Pn1part4,Pn1part5,Pn1part6,multiplier1,multiplier1part0,Pn2,Pn2part0,multiplier2,multiplier2part0,Pn3,Pn3part0,Pn3part1,Pn3part2,Pn3part3,multiplier3,multiplier3part0,Pn4,Pn4part0,multiplier4,multiplier4part0] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : -(K811PhysicalTerminalSparse08.old_fluxSparse v N (N^2) Z) = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  rw [source_role v N Z h,← neg_div]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne24 v N Z h)).mpr
  simp only [targetN,targetD,targetDpart0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalOldFlux08
