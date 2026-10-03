import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 bdd688645940d49a1a182dfe3de3cbdf2284f5f6a45f95d7fe28caf4c0bd8d49; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color7Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 1), ([0,7,2,7,0], 0), ([0,7,4,7,0], 0), ([0,7,6,7,0], 0), ([0,7,8,7,0], 0), ([0,7,10,7,0], 0), ([0,7,12,7,0], 0), ([0,7,14,7,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 49), ([0,7,2,7,0], 8), ([0,7,4,7,0], 54), ([0,7,6,7,0], 47), ([0,7,8,7,0], 87), ([0,7,10,7,0], 44), ([0,7,12,7,0], 107), ([0,7,14,7,0], 40)]
def table2 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 21), ([0,7,2,7,0], 106), ([0,7,4,7,0], 83), ([0,7,6,7,0], 71), ([0,7,8,7,0], 2), ([0,7,10,7,0], 65), ([0,7,12,7,0], 96), ([0,7,14,7,0], 17)]
def table3 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 64), ([0,7,2,7,0], 5), ([0,7,4,7,0], 108), ([0,7,6,7,0], 56), ([0,7,8,7,0], 5), ([0,7,10,7,0], 111), ([0,7,12,7,0], 83), ([0,7,14,7,0], 2)]
def table4 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 93), ([0,7,2,7,0], 111), ([0,7,4,7,0], 102), ([0,7,6,7,0], 77), ([0,7,8,7,0], 79), ([0,7,10,7,0], 86), ([0,7,12,7,0], 18), ([0,7,14,7,0], 5)]
def table5 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 99), ([0,7,2,7,0], 64), ([0,7,4,7,0], 52), ([0,7,6,7,0], 1), ([0,7,8,7,0], 77), ([0,7,10,7,0], 90), ([0,7,12,7,0], 82), ([0,7,14,7,0], 107)]
def table6 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 108), ([0,7,2,7,0], 35), ([0,7,4,7,0], 84), ([0,7,6,7,0], 74), ([0,7,8,7,0], 23), ([0,7,10,7,0], 32), ([0,7,12,7,0], 45), ([0,7,14,7,0], 99)]
def table7 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 87), ([0,7,2,7,0], 88), ([0,7,4,7,0], 14), ([0,7,6,7,0], 52), ([0,7,8,7,0], 1), ([0,7,10,7,0], 39), ([0,7,12,7,0], 106), ([0,7,14,7,0], 5)]
def table8 : List (List ℕ × ZMod 113) := [([0,7,0,7,0], 24), ([0,7,2,7,0], 47), ([0,7,4,7,0], 17), ([0,7,6,7,0], 102), ([0,7,8,7,0], 81), ([0,7,10,7,0], 96), ([0,7,12,7,0], 73), ([0,7,14,7,0], 106)]
theorem initial : listTab (paths 7 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 7 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 7
    (paths 7 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 7 (paths 7 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 7 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 7 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color7 : EngineP.jones (12 : ZMod 113) PlatSources.p811 7 = 112 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 7 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color7
end JonesRec.Ore.Check.K811.Jones113.Color7Table
