import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step2Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition2 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table2) (-1 : ℤ) [0,12,24,12,0])] = table3
  rw [transition2_coordinate0, transition2_coordinate1, transition2_coordinate2, transition2_coordinate3, transition2_coordinate4, transition2_coordinate5, transition2_coordinate6, transition2_coordinate7, transition2_coordinate8, transition2_coordinate9, transition2_coordinate10, transition2_coordinate11, transition2_coordinate12]
  rfl
#print axioms transition2
end JonesRec.Ore.Check.K811.Jones113.Color12Table
