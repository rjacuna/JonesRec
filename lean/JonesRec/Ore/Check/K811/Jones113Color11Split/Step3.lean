import JonesRec.Ore.Check.K811.Jones113Color11Split.Data
namespace JonesRec.Ore.Check.K811.Jones113.Color11Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition3 : stepList (12 : ZMod 113) 11
    (paths 11 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
#print axioms transition3
end JonesRec.Ore.Check.K811.Jones113.Color11Table
