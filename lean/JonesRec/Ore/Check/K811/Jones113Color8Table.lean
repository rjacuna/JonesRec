import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 5b4fa5ae48f1b62ff01276fa6258c37b3c9c6a0f12d467e3af83f7d867aa33b5; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color8Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 1), ([0,8,2,8,0], 0), ([0,8,4,8,0], 0), ([0,8,6,8,0], 0), ([0,8,8,8,0], 0), ([0,8,10,8,0], 0), ([0,8,12,8,0], 0), ([0,8,14,8,0], 0), ([0,8,16,8,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 79), ([0,8,2,8,0], 60), ([0,8,4,8,0], 85), ([0,8,6,8,0], 5), ([0,8,8,8,0], 50), ([0,8,10,8,0], 54), ([0,8,12,8,0], 81), ([0,8,14,8,0], 45), ([0,8,16,8,0], 109)]
def table2 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 62), ([0,8,2,8,0], 20), ([0,8,4,8,0], 12), ([0,8,6,8,0], 60), ([0,8,8,8,0], 48), ([0,8,10,8,0], 64), ([0,8,12,8,0], 61), ([0,8,14,8,0], 29), ([0,8,16,8,0], 72)]
def table3 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 52), ([0,8,2,8,0], 43), ([0,8,4,8,0], 55), ([0,8,6,8,0], 60), ([0,8,8,8,0], 23), ([0,8,10,8,0], 111), ([0,8,12,8,0], 9), ([0,8,14,8,0], 34), ([0,8,16,8,0], 51)]
def table4 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 8), ([0,8,2,8,0], 81), ([0,8,4,8,0], 75), ([0,8,6,8,0], 46), ([0,8,8,8,0], 12), ([0,8,10,8,0], 57), ([0,8,12,8,0], 2), ([0,8,14,8,0], 40), ([0,8,16,8,0], 102)]
def table5 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 16), ([0,8,2,8,0], 42), ([0,8,4,8,0], 48), ([0,8,6,8,0], 42), ([0,8,8,8,0], 6), ([0,8,10,8,0], 20), ([0,8,12,8,0], 103), ([0,8,14,8,0], 48), ([0,8,16,8,0], 95)]
def table6 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 28), ([0,8,2,8,0], 79), ([0,8,4,8,0], 107), ([0,8,6,8,0], 42), ([0,8,8,8,0], 17), ([0,8,10,8,0], 70), ([0,8,12,8,0], 93), ([0,8,14,8,0], 29), ([0,8,16,8,0], 72)]
def table7 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 49), ([0,8,2,8,0], 6), ([0,8,4,8,0], 29), ([0,8,6,8,0], 42), ([0,8,8,8,0], 67), ([0,8,10,8,0], 19), ([0,8,12,8,0], 73), ([0,8,14,8,0], 34), ([0,8,16,8,0], 51)]
def table8 : List (List ℕ × ZMod 113) := [([0,8,0,8,0], 78), ([0,8,2,8,0], 108), ([0,8,4,8,0], 109), ([0,8,6,8,0], 20), ([0,8,8,8,0], 53), ([0,8,10,8,0], 35), ([0,8,12,8,0], 105), ([0,8,14,8,0], 35), ([0,8,16,8,0], 111)]
theorem initial : listTab (paths 8 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 8 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 8
    (paths 8 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 8 (paths 8 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 8 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 8 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color8 : EngineP.jones (12 : ZMod 113) PlatSources.p811 8 = 63 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 8 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color8
end JonesRec.Ore.Check.K811.Jones113.Color8Table
