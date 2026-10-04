import JonesRec.Ore.Check.K811.SharedWeightedClass1.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass1.Weights.Weight03
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class1
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss5 : ZMod ww.p := 593321735
def weightNat4 : ℕ := 927627881
theorem coefficient4 : ee.getD 4 0 * ss4 * (DD xx4 * Di) = (weightNat4 : ZMod ww.p) := by decide +kernel
theorem spos4 : ss4 * (denv xx4 * iv (numv xx4)) = ss5 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.coefficient4
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.spos4
