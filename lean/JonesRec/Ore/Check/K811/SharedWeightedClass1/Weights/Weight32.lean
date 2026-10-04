import JonesRec.Ore.Check.K811.SharedWeightedClass1.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass1.Weights.Weight31
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class1
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss33 : ZMod ww.p := 824067804
def weightNat32 : ℕ := 191001469
theorem coefficient32 : ee.getD 32 0 * ss32 * (DD xx32 * Di) = (weightNat32 : ZMod ww.p) := by decide +kernel
theorem spos32 : ss32 * (denv xx32 * iv (numv xx32)) = ss33 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.coefficient32
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.spos32
