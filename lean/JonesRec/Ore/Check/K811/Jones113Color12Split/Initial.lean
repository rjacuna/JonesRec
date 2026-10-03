import JonesRec.Ore.Check.K811.Jones113Color12Split.Data
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem initial : listTab (paths 12 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 12 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
#print axioms initial
end JonesRec.Ore.Check.K811.Jones113.Color12Table
