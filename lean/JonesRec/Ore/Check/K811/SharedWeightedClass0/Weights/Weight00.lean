import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame00
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
def ss0 : ZMod ww.p := 1
def ss1 : ZMod ww.p := 793505602
def weightNat0 : ℕ := 634640782
theorem coefficient0 : ee.getD 0 0 * ss0 * (DD xx0 * Di) = (weightNat0 : ZMod ww.p) := by decide +kernel
theorem spos0 : ss0 * (denv xx0 * iv (numv xx0)) = ss1 := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.coefficient0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.spos0
