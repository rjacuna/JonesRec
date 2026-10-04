import JonesRec.Ore.Check.K811.SharedWeightedClass1.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass1.Weights.Weight00
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class1
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss2 : ZMod ww.p := 498290971
def weightNat1 : ℕ := 291504209
theorem coefficient1 : ee.getD 1 0 * ss1 * (DD xx1 * Di) = (weightNat1 : ZMod ww.p) := by decide +kernel
theorem spos1 : ss1 * (denv xx1 * iv (numv xx1)) = ss2 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.coefficient1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.spos1
