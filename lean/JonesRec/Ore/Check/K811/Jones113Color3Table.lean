import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 a909455bd079c8fa2e46cba8aa108cd59c399561447f91b5d316d06db32c93be; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color3Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 1), ([0,3,2,3,0], 0), ([0,3,4,3,0], 0), ([0,3,6,3,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 68), ([0,3,2,3,0], 104), ([0,3,4,3,0], 47), ([0,3,6,3,0], 38)]
def table2 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 45), ([0,3,2,3,0], 29), ([0,3,4,3,0], 52), ([0,3,6,3,0], 92)]
def table3 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 111), ([0,3,2,3,0], 98), ([0,3,4,3,0], 92), ([0,3,6,3,0], 106)]
def table4 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 88), ([0,3,2,3,0], 72), ([0,3,4,3,0], 86), ([0,3,6,3,0], 89)]
def table5 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 49), ([0,3,2,3,0], 107), ([0,3,4,3,0], 91), ([0,3,6,3,0], 92)]
def table6 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 38), ([0,3,2,3,0], 7), ([0,3,4,3,0], 48), ([0,3,6,3,0], 106)]
def table7 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 41), ([0,3,2,3,0], 86), ([0,3,4,3,0], 111), ([0,3,6,3,0], 73)]
def table8 : List (List ℕ × ZMod 113) := [([0,3,0,3,0], 61), ([0,3,2,3,0], 109), ([0,3,4,3,0], 13), ([0,3,6,3,0], 63)]
theorem initial : listTab (paths 3 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 3 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 3
    (paths 3 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 3 (paths 3 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 3 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 3 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color3 : EngineP.jones (12 : ZMod 113) PlatSources.p811 3 = 2 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 3 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color3
end JonesRec.Ore.Check.K811.Jones113.Color3Table
