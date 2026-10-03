import JonesRec.Ore.Check.K811.Jones113Color11Split.Data
namespace JonesRec.Ore.Check.K811.Jones113.Color11Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition6 : stepList (12 : ZMod 113) 11
    (paths 11 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
#print axioms transition6
end JonesRec.Ore.Check.K811.Jones113.Color11Table
