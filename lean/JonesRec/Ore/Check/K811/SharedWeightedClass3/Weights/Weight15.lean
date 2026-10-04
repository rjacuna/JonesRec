import JonesRec.Ore.Check.K811.SharedWeightedClass3.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass3.Weights.Weight14
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class3
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss16 : ZMod ww.p := 386155808
def weightNat15 : ℕ := 846721335
theorem coefficient15 : ee.getD 15 0 * ss15 * (DD xx15 * Di) = (weightNat15 : ZMod ww.p) := by decide +kernel
theorem spos15 : ss15 * (denv xx15 * iv (numv xx15)) = ss16 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class3
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class3.coefficient15
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class3.spos15
