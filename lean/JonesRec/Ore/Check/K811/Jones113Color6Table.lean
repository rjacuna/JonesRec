import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 ad11ba8c7501b510bc91b56e4989c4a7d32b948e8e645f2c2c9e979ba2f1550c; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color6Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 1), ([0,6,2,6,0], 0), ([0,6,4,6,0], 0), ([0,6,6,6,0], 0), ([0,6,8,6,0], 0), ([0,6,10,6,0], 0), ([0,6,12,6,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 30), ([0,6,2,6,0], 85), ([0,6,4,6,0], 48), ([0,6,6,6,0], 60), ([0,6,8,6,0], 64), ([0,6,10,6,0], 27), ([0,6,12,6,0], 60)]
def table2 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 64), ([0,6,2,6,0], 87), ([0,6,4,6,0], 4), ([0,6,6,6,0], 40), ([0,6,8,6,0], 34), ([0,6,10,6,0], 83), ([0,6,12,6,0], 23)]
def table3 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 83), ([0,6,2,6,0], 18), ([0,6,4,6,0], 98), ([0,6,6,6,0], 70), ([0,6,8,6,0], 65), ([0,6,10,6,0], 14), ([0,6,12,6,0], 24)]
def table4 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 64), ([0,6,2,6,0], 16), ([0,6,4,6,0], 2), ([0,6,6,6,0], 69), ([0,6,8,6,0], 7), ([0,6,10,6,0], 20), ([0,6,12,6,0], 82)]
def table5 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 50), ([0,6,2,6,0], 47), ([0,6,4,6,0], 58), ([0,6,6,6,0], 72), ([0,6,8,6,0], 38), ([0,6,10,6,0], 40), ([0,6,12,6,0], 14)]
def table6 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 26), ([0,6,2,6,0], 37), ([0,6,4,6,0], 65), ([0,6,6,6,0], 13), ([0,6,8,6,0], 66), ([0,6,10,6,0], 19), ([0,6,12,6,0], 49)]
def table7 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 9), ([0,6,2,6,0], 70), ([0,6,4,6,0], 67), ([0,6,6,6,0], 51), ([0,6,8,6,0], 73), ([0,6,10,6,0], 74), ([0,6,12,6,0], 2)]
def table8 : List (List ℕ × ZMod 113) := [([0,6,0,6,0], 17), ([0,6,2,6,0], 52), ([0,6,4,6,0], 65), ([0,6,6,6,0], 25), ([0,6,8,6,0], 46), ([0,6,10,6,0], 31), ([0,6,12,6,0], 26)]
theorem initial : listTab (paths 6 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 6 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 6
    (paths 6 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 6 (paths 6 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 6 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 6 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color6 : EngineP.jones (12 : ZMod 113) PlatSources.p811 6 = 17 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 6 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color6
end JonesRec.Ore.Check.K811.Jones113.Color6Table
