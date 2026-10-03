import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step3Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition3 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table3) (2 : ℤ) [0,12,24,12,0])] = table4
  rw [transition3_coordinate0, transition3_coordinate1, transition3_coordinate2, transition3_coordinate3, transition3_coordinate4, transition3_coordinate5, transition3_coordinate6, transition3_coordinate7, transition3_coordinate8, transition3_coordinate9, transition3_coordinate10, transition3_coordinate11, transition3_coordinate12]
  rfl
#print axioms transition3
end JonesRec.Ore.Check.K811.Jones113.Color12Table
