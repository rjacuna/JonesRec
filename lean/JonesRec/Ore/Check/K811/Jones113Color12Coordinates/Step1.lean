import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step1Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition1 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table1) (2 : ℤ) [0,12,24,12,0])] = table2
  rw [transition1_coordinate0, transition1_coordinate1, transition1_coordinate2, transition1_coordinate3, transition1_coordinate4, transition1_coordinate5, transition1_coordinate6, transition1_coordinate7, transition1_coordinate8, transition1_coordinate9, transition1_coordinate10, transition1_coordinate11, transition1_coordinate12]
  rfl
#print axioms transition1
end JonesRec.Ore.Check.K811.Jones113.Color12Table
