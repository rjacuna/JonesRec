import JonesRec.Skein.K811PhysicalTerminalQuotient08Clearings00
import JonesRec.Skein.K811PhysicalTerminalQuotient08Clearings01
import JonesRec.Skein.K811PhysicalTerminalQuotient08Clearings02
import JonesRec.Skein.K811PhysicalTerminalQuotient08Data
import JonesRec.Skein.K811PhysicalTerminalQuotient08Products00
import JonesRec.Skein.K811PhysicalTerminalQuotient08Products01
import JonesRec.Skein.K811PhysicalTerminalQuotient08Products02
namespace JonesRec.Skein.K811PhysicalTerminalQuotient08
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
  have he : (commonD v N (N^2) Z) = (65536 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^8*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor2)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor3)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [commonD,commonDpart0,commonDpart1,commonDpart2,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor2,factor3,factor4,factor5,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (65536 : K) ≠ 0) (pow_ne_zero 8 h.f0)) (pow_ne_zero 10 h.f1)) (pow_ne_zero 1 h.f2)) (pow_ne_zero 1 h.f3)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 3 h.f11)) (pow_ne_zero 3 h.f12)) (pow_ne_zero 1 h.f13)) (pow_ne_zero 1 h.f14)) (pow_ne_zero 1 h.f15))
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (1 : K) := by simp only [targetD,targetDpart0,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> ring
  rw [he]
  exact (by norm_num : (1 : K) ≠ 0)
theorem target_clearing (v N Z : K) : (targetD v N (N^2) Z)*(targetMultiplier v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [targetD,targetDpart0,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,targetMultiplierpart2,commonD,commonDpart0,commonDpart1,commonDpart2] <;> ring
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse08.quotientSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse08.quotientSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h,product4 v N Z h,product5 v N Z h,product6 v N Z h,product7 v N Z h,product8 v N Z h,product9 v N Z h]
  have e0 := Holonomic.FirstFluxCommonDenominator.fraction (Pn0 v N (N^2) Z) (Pd0 v N (N^2) Z) (multiplier0 v N (N^2) Z) (commonD v N (N^2) Z) (Pd0_ne v N Z h) (commonD_ne v N Z h) (clearing0 v N Z)
  have e1 := Holonomic.FirstFluxCommonDenominator.fraction (Pn1 v N (N^2) Z) (Pd1 v N (N^2) Z) (multiplier1 v N (N^2) Z) (commonD v N (N^2) Z) (Pd1_ne v N Z h) (commonD_ne v N Z h) (clearing1 v N Z)
  have e2 := Holonomic.FirstFluxCommonDenominator.fraction (Pn2 v N (N^2) Z) (Pd2 v N (N^2) Z) (multiplier2 v N (N^2) Z) (commonD v N (N^2) Z) (Pd2_ne v N Z h) (commonD_ne v N Z h) (clearing2 v N Z)
  have e3 := Holonomic.FirstFluxCommonDenominator.fraction (Pn3 v N (N^2) Z) (Pd3 v N (N^2) Z) (multiplier3 v N (N^2) Z) (commonD v N (N^2) Z) (Pd3_ne v N Z h) (commonD_ne v N Z h) (clearing3 v N Z)
  have e4 := Holonomic.FirstFluxCommonDenominator.fraction (Pn4 v N (N^2) Z) (Pd4 v N (N^2) Z) (multiplier4 v N (N^2) Z) (commonD v N (N^2) Z) (Pd4_ne v N Z h) (commonD_ne v N Z h) (clearing4 v N Z)
  have e5 := Holonomic.FirstFluxCommonDenominator.fraction (Pn5 v N (N^2) Z) (Pd5 v N (N^2) Z) (multiplier5 v N (N^2) Z) (commonD v N (N^2) Z) (Pd5_ne v N Z h) (commonD_ne v N Z h) (clearing5 v N Z)
  have e6 := Holonomic.FirstFluxCommonDenominator.fraction (Pn6 v N (N^2) Z) (Pd6 v N (N^2) Z) (multiplier6 v N (N^2) Z) (commonD v N (N^2) Z) (Pd6_ne v N Z h) (commonD_ne v N Z h) (clearing6 v N Z)
  have e7 := Holonomic.FirstFluxCommonDenominator.fraction (Pn7 v N (N^2) Z) (Pd7 v N (N^2) Z) (multiplier7 v N (N^2) Z) (commonD v N (N^2) Z) (Pd7_ne v N Z h) (commonD_ne v N Z h) (clearing7 v N Z)
  have e8 := Holonomic.FirstFluxCommonDenominator.fraction (Pn8 v N (N^2) Z) (Pd8 v N (N^2) Z) (multiplier8 v N (N^2) Z) (commonD v N (N^2) Z) (Pd8_ne v N Z h) (commonD_ne v N Z h) (clearing8 v N Z)
  have e9 := Holonomic.FirstFluxCommonDenominator.fraction (Pn9 v N (N^2) Z) (Pd9 v N (N^2) Z) (multiplier9 v N (N^2) Z) (commonD v N (N^2) Z) (Pd9_ne v N Z h) (commonD_ne v N Z h) (clearing9 v N Z)
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  simp only [← add_div]
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  rw [et]
  congr 1
  simp only [targetN,targetMultiplier,targetMultiplierpart0,targetMultiplierpart1,targetMultiplierpart2,Pn0,Pn0part0,multiplier0,multiplier0part0,Pn1,Pn1part0,multiplier1,multiplier1part0,Pn2,Pn2part0,multiplier2,multiplier2part0,Pn3,Pn3part0,multiplier3,multiplier3part0,Pn4,Pn4part0,multiplier4,multiplier4part0,Pn5,Pn5part0,multiplier5,multiplier5part0,Pn6,Pn6part0,multiplier6,multiplier6part0,Pn7,Pn7part0,multiplier7,multiplier7part0,Pn8,Pn8part0,multiplier8,multiplier8part0,Pn9,Pn9part0,multiplier9,multiplier9part0] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse08.quotientSparse v N (N^2) Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p23 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p24 := by
  rw [source_role v N Z h]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne24 v N Z h)).mpr
  simp only [targetN,targetD,targetDpart0,K811PhysicalTerminalBalances.p23,K811PhysicalTerminalBalances.p24,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalQuotient08
