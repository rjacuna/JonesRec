import JonesRec.Ore.Check.K811.SharedWeightedClass1.FrameBank
import JonesRec.Ore.Check.K811.SharedWeightedClass1.Weights.Weight05
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class1
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss7 : ZMod ww.p := 989330640
def weightNat6 : ℕ := 982080785
theorem coefficient6 : ee.getD 6 0 * ss6 * (DD xx6 * Di) = (weightNat6 : ZMod ww.p) := by decide +kernel
theorem spos6 : ss6 * (denv xx6 * iv (numv xx6)) = ss7 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.coefficient6
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class1.spos6
