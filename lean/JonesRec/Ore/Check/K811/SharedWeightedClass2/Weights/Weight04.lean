import JonesRec.Ore.Check.K811.SharedWeightedClass2.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass2.Weights.Weight03
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class2
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss5 : ZMod ww.p := 34431262
def weightNat4 : ℕ := 59361206
theorem coefficient4 : ee.getD 4 0 * ss4 * (DD xx4 * Di) = (weightNat4 : ZMod ww.p) := by decide +kernel
theorem spos4 : ss4 * (denv xx4 * iv (numv xx4)) = ss5 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.coefficient4
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.spos4
