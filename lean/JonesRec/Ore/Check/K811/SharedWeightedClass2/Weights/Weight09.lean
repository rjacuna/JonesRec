import JonesRec.Ore.Check.K811.SharedWeightedClass2.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass2.Weights.Weight08
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class2
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss10 : ZMod ww.p := 632734915
def weightNat9 : ℕ := 678642786
theorem coefficient9 : ee.getD 9 0 * ss9 * (DD xx9 * Di) = (weightNat9 : ZMod ww.p) := by decide +kernel
theorem spos9 : ss9 * (denv xx9 * iv (numv xx9)) = ss10 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.coefficient9
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.spos9
