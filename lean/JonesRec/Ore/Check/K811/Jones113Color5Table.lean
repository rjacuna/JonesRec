import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 23561a71333fe8fe8e4496d28f8a48f011011c55a38891e7c8497a2291e026fe; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color5Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 1), ([0,5,2,5,0], 0), ([0,5,4,5,0], 0), ([0,5,6,5,0], 0), ([0,5,8,5,0], 0), ([0,5,10,5,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 75), ([0,5,2,5,0], 56), ([0,5,4,5,0], 42), ([0,5,6,5,0], 104), ([0,5,8,5,0], 4), ([0,5,10,5,0], 43)]
def table2 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 66), ([0,5,2,5,0], 10), ([0,5,4,5,0], 112), ([0,5,6,5,0], 3), ([0,5,8,5,0], 3), ([0,5,10,5,0], 66)]
def table3 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 63), ([0,5,2,5,0], 22), ([0,5,4,5,0], 54), ([0,5,6,5,0], 53), ([0,5,8,5,0], 56), ([0,5,10,5,0], 13)]
def table4 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 48), ([0,5,2,5,0], 43), ([0,5,4,5,0], 94), ([0,5,6,5,0], 104), ([0,5,8,5,0], 54), ([0,5,10,5,0], 44)]
def table5 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 45), ([0,5,2,5,0], 45), ([0,5,4,5,0], 67), ([0,5,6,5,0], 6), ([0,5,8,5,0], 67), ([0,5,10,5,0], 6)]
def table6 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 7), ([0,5,2,5,0], 99), ([0,5,4,5,0], 111), ([0,5,6,5,0], 106), ([0,5,8,5,0], 83), ([0,5,10,5,0], 32)]
def table7 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 94), ([0,5,2,5,0], 37), ([0,5,4,5,0], 108), ([0,5,6,5,0], 27), ([0,5,8,5,0], 5), ([0,5,10,5,0], 20)]
def table8 : List (List ℕ × ZMod 113) := [([0,5,0,5,0], 47), ([0,5,2,5,0], 85), ([0,5,4,5,0], 46), ([0,5,6,5,0], 48), ([0,5,8,5,0], 71), ([0,5,10,5,0], 82)]
theorem initial : listTab (paths 5 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 5 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 5
    (paths 5 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 5 (paths 5 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 5 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 5 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color5 : EngineP.jones (12 : ZMod 113) PlatSources.p811 5 = 10 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 5 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color5
end JonesRec.Ore.Check.K811.Jones113.Color5Table
