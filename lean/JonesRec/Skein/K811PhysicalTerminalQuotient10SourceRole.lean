import JonesRec.Skein.K811PhysicalTerminalQuotient10SumCommon
import JonesRec.Skein.K811PhysicalTerminalQuotient10FractionSum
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
theorem source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse10.quotientSparse v N (N^2) Z = (targetN v N (N^2) Z)/(targetD v N (N^2) Z) := by
  have et := Holonomic.FirstFluxCommonDenominator.fraction (targetN v N (N^2) Z) (targetD v N (N^2) Z) (targetMultiplier v N (N^2) Z) (commonD v N (N^2) Z) (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)
  exact (product_sum v N Z h).trans ((fraction_sum v N Z h).trans
    ((sum_common ((Pn0 v N (N^2) Z)*(multiplier0 v N (N^2) Z)) ((Pn1 v N (N^2) Z)*(multiplier1 v N (N^2) Z)) ((Pn2 v N (N^2) Z)*(multiplier2 v N (N^2) Z)) ((Pn3 v N (N^2) Z)*(multiplier3 v N (N^2) Z)) ((Pn4 v N (N^2) Z)*(multiplier4 v N (N^2) Z)) ((Pn5 v N (N^2) Z)*(multiplier5 v N (N^2) Z)) ((Pn6 v N (N^2) Z)*(multiplier6 v N (N^2) Z)) ((Pn7 v N (N^2) Z)*(multiplier7 v N (N^2) Z)) ((Pn8 v N (N^2) Z)*(multiplier8 v N (N^2) Z)) ((Pn9 v N (N^2) Z)*(multiplier9 v N (N^2) Z)) ((Pn10 v N (N^2) Z)*(multiplier10 v N (N^2) Z)) ((Pn11 v N (N^2) Z)*(multiplier11 v N (N^2) Z)) ((Pn12 v N (N^2) Z)*(multiplier12 v N (N^2) Z)) ((Pn13 v N (N^2) Z)*(multiplier13 v N (N^2) Z)) ((Pn14 v N (N^2) Z)*(multiplier14 v N (N^2) Z)) ((Pn15 v N (N^2) Z)*(multiplier15 v N (N^2) Z)) ((Pn16 v N (N^2) Z)*(multiplier16 v N (N^2) Z)) ((Pn17 v N (N^2) Z)*(multiplier17 v N (N^2) Z)) ((Pn18 v N (N^2) Z)*(multiplier18 v N (N^2) Z)) ((Pn19 v N (N^2) Z)*(multiplier19 v N (N^2) Z)) ((Pn20 v N (N^2) Z)*(multiplier20 v N (N^2) Z)) ((Pn21 v N (N^2) Z)*(multiplier21 v N (N^2) Z)) ((Pn22 v N (N^2) Z)*(multiplier22 v N (N^2) Z)) ((Pn23 v N (N^2) Z)*(multiplier23 v N (N^2) Z)) ((Pn24 v N (N^2) Z)*(multiplier24 v N (N^2) Z)) (commonD v N (N^2) Z)).trans
      ((congrArg (fun x : K => x / commonD v N (N^2) Z) (numerator_sum v N Z)).trans et.symm)))
#print axioms source_role
end
end JonesRec.Skein.K811PhysicalTerminalQuotient10
