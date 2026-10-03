import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate0
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate1
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate2
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate3
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate4
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate5
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate6
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate7
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate8
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate9
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate10
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate11
import JonesRec.Ore.Check.K811.Jones113Color12Coordinates.Step6Coordinate12
namespace JonesRec.Ore.Check.K811.Jones113.Color12Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem transition6 : stepList (12 : ZMod 113) 12
    (paths 12 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  change [([0,12,0,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,0,12,0]), ([0,12,2,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,2,12,0]), ([0,12,4,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,4,12,0]), ([0,12,6,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,6,12,0]), ([0,12,8,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,8,12,0]), ([0,12,10,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,10,12,0]), ([0,12,12,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,12,12,0]), ([0,12,14,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,14,12,0]), ([0,12,16,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,16,12,0]), ([0,12,18,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,18,12,0]), ([0,12,20,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,20,12,0]), ([0,12,22,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,22,12,0]), ([0,12,24,12,0], letterPlain (12 : ZMod 113) 12 (paths 12 (2 * PlatSources.p811.b)) (listLook table6) (-1 : ℤ) [0,12,24,12,0])] = table7
  rw [transition6_coordinate0, transition6_coordinate1, transition6_coordinate2, transition6_coordinate3, transition6_coordinate4, transition6_coordinate5, transition6_coordinate6, transition6_coordinate7, transition6_coordinate8, transition6_coordinate9, transition6_coordinate10, transition6_coordinate11, transition6_coordinate12]
  rfl
#print axioms transition6
end JonesRec.Ore.Check.K811.Jones113.Color12Table
