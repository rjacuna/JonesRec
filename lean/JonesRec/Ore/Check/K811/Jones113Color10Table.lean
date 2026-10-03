import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 7a3656ba180f02489cfda08b32cad91279d68375582729d15bf3673e84e9234a; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color10Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 1), ([0,10,2,10,0], 0), ([0,10,4,10,0], 0), ([0,10,6,10,0], 0), ([0,10,8,10,0], 0), ([0,10,10,10,0], 0), ([0,10,12,10,0], 0), ([0,10,14,10,0], 0), ([0,10,16,10,0], 0), ([0,10,18,10,0], 0), ([0,10,20,10,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 18), ([0,10,2,10,0], 10), ([0,10,4,10,0], 70), ([0,10,6,10,0], 1), ([0,10,8,10,0], 46), ([0,10,10,10,0], 101), ([0,10,12,10,0], 38), ([0,10,14,10,0], 34), ([0,10,16,10,0], 86), ([0,10,18,10,0], 20), ([0,10,20,10,0], 99)]
def table2 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 19), ([0,10,2,10,0], 31), ([0,10,4,10,0], 2), ([0,10,6,10,0], 75), ([0,10,8,10,0], 64), ([0,10,10,10,0], 17), ([0,10,12,10,0], 111), ([0,10,14,10,0], 90), ([0,10,16,10,0], 71), ([0,10,18,10,0], 107), ([0,10,20,10,0], 63)]
def table3 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 33), ([0,10,2,10,0], 41), ([0,10,4,10,0], 4), ([0,10,6,10,0], 43), ([0,10,8,10,0], 112), ([0,10,10,10,0], 65), ([0,10,12,10,0], 64), ([0,10,14,10,0], 34), ([0,10,16,10,0], 24), ([0,10,18,10,0], 101), ([0,10,20,10,0], 22)]
def table4 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 51), ([0,10,2,10,0], 33), ([0,10,4,10,0], 59), ([0,10,6,10,0], 31), ([0,10,8,10,0], 43), ([0,10,10,10,0], 59), ([0,10,12,10,0], 42), ([0,10,14,10,0], 107), ([0,10,16,10,0], 57), ([0,10,18,10,0], 16), ([0,10,20,10,0], 106)]
def table5 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 42), ([0,10,2,10,0], 74), ([0,10,4,10,0], 59), ([0,10,6,10,0], 5), ([0,10,8,10,0], 45), ([0,10,10,10,0], 43), ([0,10,12,10,0], 100), ([0,10,14,10,0], 36), ([0,10,16,10,0], 60), ([0,10,18,10,0], 38), ([0,10,20,10,0], 76)]
def table6 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 67), ([0,10,2,10,0], 76), ([0,10,4,10,0], 5), ([0,10,6,10,0], 33), ([0,10,8,10,0], 107), ([0,10,10,10,0], 78), ([0,10,12,10,0], 77), ([0,10,14,10,0], 104), ([0,10,16,10,0], 111), ([0,10,18,10,0], 76), ([0,10,20,10,0], 66)]
def table7 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 45), ([0,10,2,10,0], 75), ([0,10,4,10,0], 10), ([0,10,6,10,0], 37), ([0,10,8,10,0], 46), ([0,10,10,10,0], 39), ([0,10,12,10,0], 22), ([0,10,14,10,0], 87), ([0,10,16,10,0], 98), ([0,10,18,10,0], 39), ([0,10,20,10,0], 93)]
def table8 : List (List ℕ × ZMod 113) := [([0,10,0,10,0], 89), ([0,10,2,10,0], 8), ([0,10,4,10,0], 44), ([0,10,6,10,0], 69), ([0,10,8,10,0], 29), ([0,10,10,10,0], 28), ([0,10,12,10,0], 96), ([0,10,14,10,0], 35), ([0,10,16,10,0], 33), ([0,10,18,10,0], 64), ([0,10,20,10,0], 42)]
theorem initial : listTab (paths 10 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 10 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 10
    (paths 10 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 10 (paths 10 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 10 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 10 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color10 : EngineP.jones (12 : ZMod 113) PlatSources.p811 10 = 103 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 10 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color10
end JonesRec.Ore.Check.K811.Jones113.Color10Table
