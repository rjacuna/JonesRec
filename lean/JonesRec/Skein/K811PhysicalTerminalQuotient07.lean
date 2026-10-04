import JonesRec.Skein.K811PhysicalTerminalQuotient07Clearings00
import JonesRec.Skein.K811PhysicalTerminalQuotient07Clearings01
import JonesRec.Skein.K811PhysicalTerminalQuotient07Clearings02
import JonesRec.Skein.K811PhysicalTerminalQuotient07Clearings03
import JonesRec.Skein.K811PhysicalTerminalQuotient07Clearings04
import JonesRec.Skein.K811PhysicalTerminalQuotient07Clearings05
import JonesRec.Skein.K811PhysicalTerminalQuotient07Data
import JonesRec.Skein.K811PhysicalTerminalQuotient07Products00
import JonesRec.Skein.K811PhysicalTerminalQuotient07Products01
import JonesRec.Skein.K811PhysicalTerminalQuotient07Products02
import JonesRec.Skein.K811PhysicalTerminalQuotient07Products03
import JonesRec.Skein.K811PhysicalTerminalQuotient07Products04
import JonesRec.Skein.K811PhysicalTerminalQuotient07Products05
namespace JonesRec.Skein.K811PhysicalTerminalQuotient07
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
  have he : (commonD v N (N^2) Z) = (4294967296 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^10*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^14*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor6,factor7,factor8,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4294967296 : K) ≠ 0) (pow_ne_zero 10 h.f0)) (pow_ne_zero 14 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 3 h.f11)) (pow_ne_zero 3 h.f12)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f15))
theorem targetD_ne (v N Z : K) (h : UpperRegular v N Z) : (targetD v N (N^2) Z) ≠ 0 := by
  have he : (targetD v N (N^2) Z) = (-65536 : K)*(Recon.PolynomialCircuit.eval ![v,N,Z] factor0)^6*(Recon.PolynomialCircuit.eval ![v,N,Z] factor1)^4*(Recon.PolynomialCircuit.eval ![v,N,Z] factor4)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor5)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor6)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor7)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor8)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor9)^1*(Recon.PolynomialCircuit.eval ![v,N,Z] factor11)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor12)^3*(Recon.PolynomialCircuit.eval ![v,N,Z] factor13)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor14)^2*(Recon.PolynomialCircuit.eval ![v,N,Z] factor15)^1 := by simp only [targetD,targetDpart0,targetDpart1,targetDpart2,targetDpart3,targetDpart4,targetDpart5,targetDpart6,targetDpart7,targetDpart8,targetDpart9,Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,factor0,factor1,factor4,factor5,factor6,factor7,factor8,factor9,factor11,factor12,factor13,factor14,factor15] <;> ring
  rw [he]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-65536 : K) ≠ 0) (pow_ne_zero 6 h.f0)) (pow_ne_zero 4 h.f1)) (pow_ne_zero 1 h.f4)) (pow_ne_zero 1 h.f5)) (pow_ne_zero 1 h.f6)) (pow_ne_zero 1 h.f7)) (pow_ne_zero 1 h.f8)) (pow_ne_zero 1 h.f9)) (pow_ne_zero 3 h.f11)) (pow_ne_zero 3 h.f12)) (pow_ne_zero 2 h.f13)) (pow_ne_zero 2 h.f14)) (pow_ne_zero 1 h.f15))
theorem target_clearing (v N Z : K) : (targetD v N (N^2) Z)*(targetMultiplier v N (N^2) Z) = (commonD v N (N^2) Z) := by
  simp only [targetD,targetDpart0,targetDpart1,targetDpart2,targetDpart3,targetDpart4,targetDpart5,targetDpart6,targetDpart7,targetDpart8,targetDpart9,targetMultiplier,targetMultiplierpart0,commonD,commonDpart0,commonDpart1,commonDpart2,commonDpart3,commonDpart4,commonDpart5,commonDpart6,commonDpart7,commonDpart8,commonDpart9] <;> ring
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse07.quotientSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  unfold K811PhysicalTerminalSparse07.quotientSparse
  rw [product0 v N Z h,product1 v N Z h,product2 v N Z h,product3 v N Z h,product4 v N Z h,product5 v N Z h,product6 v N Z h,product7 v N Z h,product8 v N Z h,product9 v N Z h,product10 v N Z h,product11 v N Z h,product12 v N Z h,product13 v N Z h,product14 v N Z h,product15 v N Z h,product16 v N Z h,product17 v N Z h,product18 v N Z h,product19 v N Z h,product20 v N Z h,product21 v N Z h]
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
  have e10 := Holonomic.FirstFluxCommonDenominator.fraction (Pn10 v N (N^2) Z) (Pd10 v N (N^2) Z) (multiplier10 v N (N^2) Z) (commonD v N (N^2) Z) (Pd10_ne v N Z h) (commonD_ne v N Z h) (clearing10 v N Z)
  have e11 := Holonomic.FirstFluxCommonDenominator.fraction (Pn11 v N (N^2) Z) (Pd11 v N (N^2) Z) (multiplier11 v N (N^2) Z) (commonD v N (N^2) Z) (Pd11_ne v N Z h) (commonD_ne v N Z h) (clearing11 v N Z)
  have e12 := Holonomic.FirstFluxCommonDenominator.fraction (Pn12 v N (N^2) Z) (Pd12 v N (N^2) Z) (multiplier12 v N (N^2) Z) (commonD v N (N^2) Z) (Pd12_ne v N Z h) (commonD_ne v N Z h) (clearing12 v N Z)
  have e13 := Holonomic.FirstFluxCommonDenominator.fraction (Pn13 v N (N^2) Z) (Pd13 v N (N^2) Z) (multiplier13 v N (N^2) Z) (commonD v N (N^2) Z) (Pd13_ne v N Z h) (commonD_ne v N Z h) (clearing13 v N Z)
  have e14 := Holonomic.FirstFluxCommonDenominator.fraction (Pn14 v N (N^2) Z) (Pd14 v N (N^2) Z) (multiplier14 v N (N^2) Z) (commonD v N (N^2) Z) (Pd14_ne v N Z h) (commonD_ne v N Z h) (clearing14 v N Z)
  have e15 := Holonomic.FirstFluxCommonDenominator.fraction (Pn15 v N (N^2) Z) (Pd15 v N (N^2) Z) (multiplier15 v N (N^2) Z) (commonD v N (N^2) Z) (Pd15_ne v N Z h) (commonD_ne v N Z h) (clearing15 v N Z)
  have e16 := Holonomic.FirstFluxCommonDenominator.fraction (Pn16 v N (N^2) Z) (Pd16 v N (N^2) Z) (multiplier16 v N (N^2) Z) (commonD v N (N^2) Z) (Pd16_ne v N Z h) (commonD_ne v N Z h) (clearing16 v N Z)
  have e17 := Holonomic.FirstFluxCommonDenominator.fraction (Pn17 v N (N^2) Z) (Pd17 v N (N^2) Z) (multiplier17 v N (N^2) Z) (commonD v N (N^2) Z) (Pd17_ne v N Z h) (commonD_ne v N Z h) (clearing17 v N Z)
  have e18 := Holonomic.FirstFluxCommonDenominator.fraction (Pn18 v N (N^2) Z) (Pd18 v N (N^2) Z) (multiplier18 v N (N^2) Z) (commonD v N (N^2) Z) (Pd18_ne v N Z h) (commonD_ne v N Z h) (clearing18 v N Z)
  have e19 := Holonomic.FirstFluxCommonDenominator.fraction (Pn19 v N (N^2) Z) (Pd19 v N (N^2) Z) (multiplier19 v N (N^2) Z) (commonD v N (N^2) Z) (Pd19_ne v N Z h) (commonD_ne v N Z h) (clearing19 v N Z)
  have e20 := Holonomic.FirstFluxCommonDenominator.fraction (Pn20 v N (N^2) Z) (Pd20 v N (N^2) Z) (multiplier20 v N (N^2) Z) (commonD v N (N^2) Z) (Pd20_ne v N Z h) (commonD_ne v N Z h) (clearing20 v N Z)
  have e21 := Holonomic.FirstFluxCommonDenominator.fraction (Pn21 v N (N^2) Z) (Pd21 v N (N^2) Z) (multiplier21 v N (N^2) Z) (commonD v N (N^2) Z) (Pd21_ne v N Z h) (commonD_ne v N Z h) (clearing21 v N Z)
  rw [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21]
  simp only [← add_div]
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  rw [et]
  congr 1
  simp only [targetN,targetNpart0,targetNpart1,targetNpart2,targetNpart3,targetNpart4,targetNpart5,targetNpart6,targetNpart7,targetNpart8,targetNpart9,targetNpart10,targetNpart11,targetNpart12,targetMultiplier,targetMultiplierpart0,Pn0,Pn0part0,Pn0part1,multiplier0,multiplier0part0,multiplier0part1,Pn1,Pn1part0,multiplier1,multiplier1part0,multiplier1part1,multiplier1part2,multiplier1part3,multiplier1part4,Pn2,Pn2part0,Pn2part1,multiplier2,multiplier2part0,multiplier2part1,Pn3,Pn3part0,Pn3part1,Pn3part2,multiplier3,multiplier3part0,multiplier3part1,Pn4,Pn4part0,Pn4part1,Pn4part2,multiplier4,multiplier4part0,multiplier4part1,Pn5,Pn5part0,Pn5part1,Pn5part2,multiplier5,multiplier5part0,Pn6,Pn6part0,multiplier6,multiplier6part0,multiplier6part1,multiplier6part2,Pn7,Pn7part0,Pn7part1,multiplier7,multiplier7part0,multiplier7part1,multiplier7part2,Pn8,Pn8part0,Pn8part1,multiplier8,multiplier8part0,multiplier8part1,multiplier8part2,Pn9,Pn9part0,Pn9part1,multiplier9,multiplier9part0,multiplier9part1,Pn10,Pn10part0,Pn10part1,Pn10part2,multiplier10,multiplier10part0,multiplier10part1,Pn11,Pn11part0,Pn11part1,Pn11part2,Pn11part3,multiplier11,multiplier11part0,Pn12,Pn12part0,Pn12part1,Pn12part2,multiplier12,multiplier12part0,multiplier12part1,multiplier12part2,Pn13,Pn13part0,multiplier13,multiplier13part0,multiplier13part1,multiplier13part2,multiplier13part3,multiplier13part4,multiplier13part5,Pn14,Pn14part0,Pn14part1,Pn14part2,multiplier14,multiplier14part0,multiplier14part1,Pn15,Pn15part0,Pn15part1,Pn15part2,Pn15part3,multiplier15,multiplier15part0,Pn16,Pn16part0,Pn16part1,Pn16part2,multiplier16,multiplier16part0,Pn17,Pn17part0,Pn17part1,Pn17part2,Pn17part3,multiplier17,multiplier17part0,Pn18,Pn18part0,Pn18part1,Pn18part2,Pn18part3,multiplier18,multiplier18part0,multiplier18part1,Pn19,Pn19part0,multiplier19,multiplier19part0,multiplier19part1,multiplier19part2,multiplier19part3,multiplier19part4,Pn20,Pn20part0,Pn20part1,Pn20part2,multiplier20,multiplier20part0,Pn21,Pn21part0,Pn21part1,Pn21part2,multiplier21,multiplier21part0,multiplier21part1] <;> ring
#print axioms source_role
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse07.quotientSparse v N (N^2) Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p42 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p43 := by
  rw [source_role v N Z h]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne43 v N Z h)).mpr
  simp only [targetN,targetNpart0,targetNpart1,targetNpart2,targetNpart3,targetNpart4,targetNpart5,targetNpart6,targetNpart7,targetNpart8,targetNpart9,targetNpart10,targetNpart11,targetNpart12,targetD,targetDpart0,targetDpart1,targetDpart2,targetDpart3,targetDpart4,targetDpart5,targetDpart6,targetDpart7,targetDpart8,targetDpart9,K811PhysicalTerminalBalances.p42,K811PhysicalTerminalBalances.p43,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalQuotient07
