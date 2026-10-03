import JonesRec.Ore.Check.K811.Jones113Color12Split.Initial
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem replay : TableReplay (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 12 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 12 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color12 : EngineP.jones (12 : ZMod 113) PlatSources.p811 12 = 106 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 12 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms replay
#print axioms engine_color12
end JonesRec.Ore.Check.K811.Jones113.Color12Table
