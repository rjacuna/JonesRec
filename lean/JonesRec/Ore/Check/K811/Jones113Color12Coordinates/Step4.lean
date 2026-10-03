import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step4Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition4 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table4) (2 : ℤ) [0,12,24,12,0])] = table5
  rw [transition4_coordinate0, transition4_coordinate1, transition4_coordinate2, transition4_coordinate3, transition4_coordinate4, transition4_coordinate5, transition4_coordinate6, transition4_coordinate7, transition4_coordinate8, transition4_coordinate9, transition4_coordinate10, transition4_coordinate11, transition4_coordinate12]
  rfl
#print axioms transition4
end JonesRec.Ore.Check.K811.Jones113.Color12Table
