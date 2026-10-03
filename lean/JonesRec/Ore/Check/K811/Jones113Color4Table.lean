import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 efa12ea82989b7ce23887fc392ecab3efe14f6e9aad5b761ba3e3fa4f4467024; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color4Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 1), ([0,4,2,4,0], 0), ([0,4,4,4,0], 0), ([0,4,6,4,0], 0), ([0,4,8,4,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 18), ([0,4,2,4,0], 43), ([0,4,4,4,0], 34), ([0,4,6,4,0], 68), ([0,4,8,4,0], 16)]
def table2 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 112), ([0,4,2,4,0], 71), ([0,4,4,4,0], 29), ([0,4,6,4,0], 89), ([0,4,8,4,0], 89)]
def table3 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 30), ([0,4,2,4,0], 79), ([0,4,4,4,0], 46), ([0,4,6,4,0], 24), ([0,4,8,4,0], 68)]
def table4 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 86), ([0,4,2,4,0], 106), ([0,4,4,4,0], 92), ([0,4,6,4,0], 94), ([0,4,8,4,0], 97)]
def table5 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 74), ([0,4,2,4,0], 87), ([0,4,4,4,0], 111), ([0,4,6,4,0], 57), ([0,4,8,4,0], 93)]
def table6 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 40), ([0,4,2,4,0], 22), ([0,4,4,4,0], 28), ([0,4,6,4,0], 56), ([0,4,8,4,0], 19)]
def table7 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 43), ([0,4,2,4,0], 77), ([0,4,4,4,0], 60), ([0,4,6,4,0], 57), ([0,4,8,4,0], 78)]
def table8 : List (List ℕ × ZMod 113) := [([0,4,0,4,0], 105), ([0,4,2,4,0], 8), ([0,4,4,4,0], 39), ([0,4,6,4,0], 46), ([0,4,8,4,0], 14)]
theorem initial : listTab (paths 4 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 4 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 4
    (paths 4 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 4 (paths 4 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 4 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 4 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color4 : EngineP.jones (12 : ZMod 113) PlatSources.p811 4 = 95 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 4 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color4
end JonesRec.Ore.Check.K811.Jones113.Color4Table
