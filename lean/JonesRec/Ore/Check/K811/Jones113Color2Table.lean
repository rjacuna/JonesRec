import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 627782b809257df7fedc7061f6a7252a2d54d93b08d8166a55336bf37388010e; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color2Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 1), ([0,2,2,2,0], 0), ([0,2,4,2,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 105), ([0,2,2,2,0], 109), ([0,2,4,2,0], 2)]
def table2 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 47), ([0,2,2,2,0], 54), ([0,2,4,2,0], 3)]
def table3 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 40), ([0,2,2,2,0], 86), ([0,2,4,2,0], 6)]
def table4 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 51), ([0,2,2,2,0], 10), ([0,2,4,2,0], 21)]
def table5 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 26), ([0,2,2,2,0], 13), ([0,2,4,2,0], 52)]
def table6 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 63), ([0,2,2,2,0], 50), ([0,2,4,2,0], 104)]
def table7 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 44), ([0,2,2,2,0], 88), ([0,2,4,2,0], 95)]
def table8 : List (List ℕ × ZMod 113) := [([0,2,0,2,0], 18), ([0,2,2,2,0], 64), ([0,2,4,2,0], 63)]
theorem initial : listTab (paths 2 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 2 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 2
    (paths 2 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 2 (paths 2 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 2 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 2 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color2 : EngineP.jones (12 : ZMod 113) PlatSources.p811 2 = 82 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 2 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color2
end JonesRec.Ore.Check.K811.Jones113.Color2Table
