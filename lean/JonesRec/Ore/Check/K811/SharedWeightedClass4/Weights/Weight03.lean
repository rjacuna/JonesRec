import JonesRec.Ore.Check.K811.SharedWeightedClass4.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass4.Weights.Weight02
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class4
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss4 : ZMod ww.p := 290828349
def weightNat3 : ℕ := 161641031
theorem coefficient3 : ee.getD 3 0 * ss3 * (DD xx3 * Di) = (weightNat3 : ZMod ww.p) := by decide +kernel
theorem spos3 : ss3 * (denv xx3 * iv (numv xx3)) = ss4 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class4
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class4.coefficient3
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class4.spos3
