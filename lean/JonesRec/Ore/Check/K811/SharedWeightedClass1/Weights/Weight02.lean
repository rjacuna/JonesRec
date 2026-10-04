import JonesRec.Ore.Check.K811.SharedWeightedClass1.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass1.Weights.Weight01
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class1
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss3 : ZMod ww.p := 1015441943
def weightNat2 : ℕ := 316797213
theorem coefficient2 : ee.getD 2 0 * ss2 * (DD xx2 * Di) = (weightNat2 : ZMod ww.p) := by decide +kernel
theorem spos2 : ss2 * (denv xx2 * iv (numv xx2)) = ss3 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.coefficient2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.spos2
