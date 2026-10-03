import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step7Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition7 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table7) (2 : ℤ) [0,12,24,12,0])] = table8
  rw [transition7_coordinate0, transition7_coordinate1, transition7_coordinate2, transition7_coordinate3, transition7_coordinate4, transition7_coordinate5, transition7_coordinate6, transition7_coordinate7, transition7_coordinate8, transition7_coordinate9, transition7_coordinate10, transition7_coordinate11, transition7_coordinate12]
  rfl
#print axioms transition7
end JonesRec.Ore.Check.K811.Jones113.Color12Table
