import JonesRec.Skein.K811PhysicalTerminalQuotient10ProductSum
import JonesRec.Skein.K811PhysicalTerminalQuotient10FinalGuards
import JonesRec.Skein.K811PhysicalTerminalQuotient10Numerator
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings00
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings01
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings02
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings03
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings04
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings05
import JonesRec.Skein.K811PhysicalTerminalQuotient10Clearings06
import JonesRec.Skein.K811PhysicalTerminalQuotient10Data
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products00
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products01
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products02
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products03
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products04
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products05
import JonesRec.Skein.K811PhysicalTerminalQuotient10Products06
namespace JonesRec.Skein.K811PhysicalTerminalQuotient10
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem fraction_sum (v N Z : K) (h : UpperRegular v N Z) : (Pn0 v N (N^2) Z)/(Pd0 v N (N^2) Z) + (Pn1 v N (N^2) Z)/(Pd1 v N (N^2) Z) + (Pn2 v N (N^2) Z)/(Pd2 v N (N^2) Z) + (Pn3 v N (N^2) Z)/(Pd3 v N (N^2) Z) + (Pn4 v N (N^2) Z)/(Pd4 v N (N^2) Z) + (Pn5 v N (N^2) Z)/(Pd5 v N (N^2) Z) + (Pn6 v N (N^2) Z)/(Pd6 v N (N^2) Z) + (Pn7 v N (N^2) Z)/(Pd7 v N (N^2) Z) + (Pn8 v N (N^2) Z)/(Pd8 v N (N^2) Z) + (Pn9 v N (N^2) Z)/(Pd9 v N (N^2) Z) + (Pn10 v N (N^2) Z)/(Pd10 v N (N^2) Z) + (Pn11 v N (N^2) Z)/(Pd11 v N (N^2) Z) + (Pn12 v N (N^2) Z)/(Pd12 v N (N^2) Z) + (Pn13 v N (N^2) Z)/(Pd13 v N (N^2) Z) + (Pn14 v N (N^2) Z)/(Pd14 v N (N^2) Z) + (Pn15 v N (N^2) Z)/(Pd15 v N (N^2) Z) + (Pn16 v N (N^2) Z)/(Pd16 v N (N^2) Z) + (Pn17 v N (N^2) Z)/(Pd17 v N (N^2) Z) + (Pn18 v N (N^2) Z)/(Pd18 v N (N^2) Z) + (Pn19 v N (N^2) Z)/(Pd19 v N (N^2) Z) + (Pn20 v N (N^2) Z)/(Pd20 v N (N^2) Z) + (Pn21 v N (N^2) Z)/(Pd21 v N (N^2) Z) + (Pn22 v N (N^2) Z)/(Pd22 v N (N^2) Z) + (Pn23 v N (N^2) Z)/(Pd23 v N (N^2) Z) + (Pn24 v N (N^2) Z)/(Pd24 v N (N^2) Z) = ((Pn0 v N (N^2) Z)*(multiplier0 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn1 v N (N^2) Z)*(multiplier1 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn2 v N (N^2) Z)*(multiplier2 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn3 v N (N^2) Z)*(multiplier3 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn4 v N (N^2) Z)*(multiplier4 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn5 v N (N^2) Z)*(multiplier5 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn6 v N (N^2) Z)*(multiplier6 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn7 v N (N^2) Z)*(multiplier7 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn8 v N (N^2) Z)*(multiplier8 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn9 v N (N^2) Z)*(multiplier9 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn10 v N (N^2) Z)*(multiplier10 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn11 v N (N^2) Z)*(multiplier11 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn12 v N (N^2) Z)*(multiplier12 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn13 v N (N^2) Z)*(multiplier13 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn14 v N (N^2) Z)*(multiplier14 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn15 v N (N^2) Z)*(multiplier15 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn16 v N (N^2) Z)*(multiplier16 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn17 v N (N^2) Z)*(multiplier17 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn18 v N (N^2) Z)*(multiplier18 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn19 v N (N^2) Z)*(multiplier19 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn20 v N (N^2) Z)*(multiplier20 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn21 v N (N^2) Z)*(multiplier21 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn22 v N (N^2) Z)*(multiplier22 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn23 v N (N^2) Z)*(multiplier23 v N (N^2) Z))/(commonD v N (N^2) Z) + ((Pn24 v N (N^2) Z)*(multiplier24 v N (N^2) Z))/(commonD v N (N^2) Z) := by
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
  have e22 := Holonomic.FirstFluxCommonDenominator.fraction (Pn22 v N (N^2) Z) (Pd22 v N (N^2) Z) (multiplier22 v N (N^2) Z) (commonD v N (N^2) Z) (Pd22_ne v N Z h) (commonD_ne v N Z h) (clearing22 v N Z)
  have e23 := Holonomic.FirstFluxCommonDenominator.fraction (Pn23 v N (N^2) Z) (Pd23 v N (N^2) Z) (multiplier23 v N (N^2) Z) (commonD v N (N^2) Z) (Pd23_ne v N Z h) (commonD_ne v N Z h) (clearing23 v N Z)
  have e24 := Holonomic.FirstFluxCommonDenominator.fraction (Pn24 v N (N^2) Z) (Pd24 v N (N^2) Z) (multiplier24 v N (N^2) Z) (commonD v N (N^2) Z) (Pd24_ne v N Z h) (commonD_ne v N Z h) (clearing24 v N Z)
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  exact (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) e0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11) e12) e13) e14) e15) e16) e17) e18) e19) e20) e21) e22) e23) e24)
#print axioms fraction_sum
end
end JonesRec.Skein.K811PhysicalTerminalQuotient10
