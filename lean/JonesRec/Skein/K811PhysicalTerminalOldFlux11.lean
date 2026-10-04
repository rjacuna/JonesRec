import JonesRec.Skein.K811PhysicalTerminalOldFlux11Data
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products00
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products01
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products02
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products03
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products04
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products05
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products06
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products07
import JonesRec.Skein.K811PhysicalTerminalOldFlux11Products08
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
theorem commonD_ne (v N Z : K) (h : UpperRegular v N Z) : (commonD v N (N^2) Z) ≠ 0 := by
  have he : (commonD v N (N^2) Z) = (1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem clearing0 (v N Z : K) : (Pd0 v N (N^2) Z)*(multiplier0 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd0,Pd0part0,Pd0part1,Pd0part2,multiplier0,multiplier0part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing1 (v N Z : K) : (Pd1 v N (N^2) Z)*(multiplier1 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd1,Pd1part0,Pd1part1,Pd1part2,Pd1part3,multiplier1,multiplier1part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing2 (v N Z : K) : (Pd2 v N (N^2) Z)*(multiplier2 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd2,Pd2part0,Pd2part1,Pd2part2,Pd2part3,Pd2part4,Pd2part5,multiplier2,multiplier2part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing3 (v N Z : K) : (Pd3 v N (N^2) Z)*(multiplier3 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd3,Pd3part0,Pd3part1,multiplier3,multiplier3part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing4 (v N Z : K) : (Pd4 v N (N^2) Z)*(multiplier4 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd4,Pd4part0,Pd4part1,multiplier4,multiplier4part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing5 (v N Z : K) : (Pd5 v N (N^2) Z)*(multiplier5 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd5,Pd5part0,Pd5part1,Pd5part2,Pd5part3,multiplier5,multiplier5part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing6 (v N Z : K) : (Pd6 v N (N^2) Z)*(multiplier6 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd6,Pd6part0,Pd6part1,multiplier6,multiplier6part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing7 (v N Z : K) : (Pd7 v N (N^2) Z)*(multiplier7 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd7,Pd7part0,multiplier7,multiplier7part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem clearing8 (v N Z : K) : (Pd8 v N (N^2) Z)*(multiplier8 v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [Pd8,Pd8part0,Pd8part1,multiplier8,multiplier8part0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (-1 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [targetD,targetDpart0,targetDpart1,targetDpart2,targetDpart3,targetDpart4,targetDpart5,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor11,factor12,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-1 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 3 h.f1)) (pow_ne_zero 2 h.f2)) (pow_ne_zero 2 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 1 h.f11)) (pow_ne_zero 1 h.f12)) (pow_ne_zero 1 h.f15))
theorem target_clearing (v N Z : K) : (targetD v N (N^2) Z)*(targetMultiplier v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [targetD,targetDpart0,targetDpart1,targetDpart2,targetDpart3,targetDpart4,targetDpart5,targetMultiplier,targetMultiplierpart0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5] <;> ring
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse11.old_fluxSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse11.old_fluxSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h,product4 v N Z h,product5 v N Z h,product6 v N Z h,product7 v N Z h,product8 v N Z h]
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (Pn0 v N (N^2) Z) (Pd0 v N (N^2) Z) (multiplier0 v N (N^2) Z) (commonD v N (N^2) Z) (Pd0_ne v N Z h) (commonD_ne v N Z h) (clearing0 v N Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (Pn1 v N (N^2) Z) (Pd1 v N (N^2) Z) (multiplier1 v N (N^2) Z) (commonD v N (N^2) Z) (Pd1_ne v N Z h) (commonD_ne v N Z h) (clearing1 v N Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (Pn2 v N (N^2) Z) (Pd2 v N (N^2) Z) (multiplier2 v N (N^2) Z) (commonD v N (N^2) Z) (Pd2_ne v N Z h) (commonD_ne v N Z h) (clearing2 v N Z)
  have e3 := Holonomic.FirstFluxCommonDenominator.fraction (Pn3 v N (N^2) Z) (Pd3 v N (N^2) Z) (multiplier3 v N (N^2) Z) (commonD v N (N^2) Z) (Pd3_ne v N Z h) (commonD_ne v N Z h) (clearing3 v N Z)
  have e4 := Holonomic.FirstFluxCommonDenominator.fraction (Pn4 v N (N^2) Z) (Pd4 v N (N^2) Z) (multiplier4 v N (N^2) Z) (commonD v N (N^2) Z) (Pd4_ne v N Z h) (commonD_ne v N Z h) (clearing4 v N Z)
  have e5 := Holonomic.FirstFluxCommonDenominator.fraction (Pn5 v N (N^2) Z) (Pd5 v N (N^2) Z) (multiplier5 v N (N^2) Z) (commonD v N (N^2) Z) (Pd5_ne v N Z h) (commonD_ne v N Z h) (clearing5 v N Z)
  have e6 := Holonomic.FirstFluxCommonDenominator.fraction (Pn6 v N (N^2) Z) (Pd6 v N (N^2) Z) (multiplier6 v N (N^2) Z) (commonD v N (N^2) Z) (Pd6_ne v N Z h) (commonD_ne v N Z h) (clearing6 v N Z)
  have e7 := Holonomic.FirstFluxCommonDenominator.fraction (Pn7 v N (N^2) Z) (Pd7 v N (N^2) Z) (multiplier7 v N (N^2) Z) (commonD v N (N^2) Z) (Pd7_ne v N Z h) (commonD_ne v N Z h) (clearing7 v N Z)
  have e8 := Holonomic.FirstFluxCommonDenominator.fraction (Pn8 v N (N^2) Z) (Pd8 v N (N^2) Z) (multiplier8 v N (N^2) Z) (commonD v N (N^2) Z) (Pd8_ne v N Z h) (commonD_ne v N Z h) (clearing8 v N Z)
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8]
  simp only [← add_div]
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  rw [et]
  congr 1
  simp only [targetN,targetNpart0,targetNpart1,targetNpart2,targetNpart3,targetNpart4,targetNpart5,targetNpart6,targetNpart7,targetNpart8,targetMultiplier,targetMultiplierpart0,Pn0,Pn0part0,Pn0part1,multiplier0,multiplier0part0,Pn1,Pn1part0,Pn1part1,multiplier1,multiplier1part0,Pn2,Pn2part0,Pn2part1,Pn2part2,Pn2part3,multiplier2,multiplier2part0,Pn3,Pn3part0,Pn3part1,multiplier3,multiplier3part0,Pn4,Pn4part0,multiplier4,multiplier4part0,Pn5,Pn5part0,Pn5part1,Pn5part2,Pn5part3,multiplier5,multiplier5part0,Pn6,Pn6part0,multiplier6,multiplier6part0,Pn7,Pn7part0,multiplier7,multiplier7part0,Pn8,Pn8part0,Pn8part1,Pn8part2,Pn8part3,Pn8part4,multiplier8,multiplier8part0] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : -(K811PhysicalTerminalSparse11.old_fluxSparse v N (N^2) Z) = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p67 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p68 := by
  rw [source_role v N Z h,← neg_div]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne68 v N Z h)).mpr
  simp only [targetN,targetNpart0,targetNpart1,targetNpart2,targetNpart3,targetNpart4,targetNpart5,targetNpart6,targetNpart7,targetNpart8,targetD,targetDpart0,targetDpart1,targetDpart2,targetDpart3,targetDpart4,targetDpart5,K811PhysicalTerminalBalances.p67,K811PhysicalTerminalBalances.p68,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalOldFlux11
