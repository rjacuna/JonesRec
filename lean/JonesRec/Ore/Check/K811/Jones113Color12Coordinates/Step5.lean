import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step5Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition5 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table5) (-1 : ℤ) [0,12,24,12,0])] = table6
  rw [transition5_coordinate0, transition5_coordinate1, transition5_coordinate2, transition5_coordinate3, transition5_coordinate4, transition5_coordinate5, transition5_coordinate6, transition5_coordinate7, transition5_coordinate8, transition5_coordinate9, transition5_coordinate10, transition5_coordinate11, transition5_coordinate12]
  rfl
#print axioms transition5
end JonesRec.Ore.Check.K811.Jones113.Color12Table
