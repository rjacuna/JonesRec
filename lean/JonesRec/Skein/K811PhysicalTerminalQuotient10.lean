import JonesRec.Skein.K811PhysicalTerminalQuotient10SignedCross
import JonesRec.Skein.K811PhysicalTerminalQuotient10SourceRole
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
theorem signed_source_role (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse10.quotientSparse v N (N^2) Z = Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p64 / Recon.PolynomialCircuit.eval ![v,N,Z] K811PhysicalTerminalBalances.p65 := by
  rw [source_role v N Z h]
  apply (div_eq_div_iff (targetD_ne v N Z h) (K811PhysicalTerminalBalances.denominator_ne65 v N Z h)).mpr
  exact signed_cross v N Z
#print axioms signed_source_role
end
end JonesRec.Skein.K811PhysicalTerminalQuotient10
