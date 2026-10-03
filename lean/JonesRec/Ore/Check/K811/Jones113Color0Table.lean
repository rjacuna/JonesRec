import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 b0539d036ef86aa9cb1fa700847ccb48fb206ab0764ca2580d5c27cd6a11d160; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color0Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table1 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table2 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table3 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table4 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table5 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table6 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table7 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
def table8 : List (List ℕ × ZMod 113) := [([0,0,0,0,0], 1)]
theorem initial : listTab (paths 0 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 0 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 0
    (paths 0 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 0 (paths 0 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 0 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 0 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color0 : EngineP.jones (12 : ZMod 113) PlatSources.p811 0 = 1 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 0 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color0
end JonesRec.Ore.Check.K811.Jones113.Color0Table
