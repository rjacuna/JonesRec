import JonesRec.Ore.Check.K811.Jones113Color11Split.Data
namespace JonesRec.Ore.Check.K811.Jones113.Color11Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition4 : stepList (12 : ZMod 113) 11
    (paths 11 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
#print axioms transition4
end JonesRec.Ore.Check.K811.Jones113.Color11Table
