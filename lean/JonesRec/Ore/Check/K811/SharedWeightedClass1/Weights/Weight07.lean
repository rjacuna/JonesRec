import JonesRec.Ore.Check.K811.SharedWeightedClass1.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass1.Weights.Weight06
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class1
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss8 : ZMod ww.p := 818738360
def weightNat7 : ℕ := 441738689
theorem coefficient7 : ee.getD 7 0 * ss7 * (DD xx7 * Di) = (weightNat7 : ZMod ww.p) := by decide +kernel
theorem spos7 : ss7 * (denv xx7 * iv (numv xx7)) = ss8 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.coefficient7
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.spos7
