import JonesRec.Ore.Check.K811.Jones113Color12Split.Data
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition3_coordinate3 : letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,6,12,0] = 100 := by
  decide +kernel
#print axioms transition3_coordinate3
end JonesRec.Ore.Check.K811.Jones113.Color12Table
