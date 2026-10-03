import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 3fe981653399429c08248422dbe71d6d845d04ccec6d2f4db382d91500e095b5; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color1Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 1), ([0,1,2,1,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 4), ([0,1,2,1,0], 66)]
def table2 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 14), ([0,1,2,1,0], 112)]
def table3 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 103), ([0,1,2,1,0], 47)]
def table4 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 75), ([0,1,2,1,0], 57)]
def table5 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 62), ([0,1,2,1,0], 83)]
def table6 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 101), ([0,1,2,1,0], 54)]
def table7 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 57), ([0,1,2,1,0], 61)]
def table8 : List (List ℕ × ZMod 113) := [([0,1,0,1,0], 7), ([0,1,2,1,0], 74)]
theorem initial : listTab (paths 1 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 1 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 1
    (paths 1 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 1 (paths 1 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 1 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 1 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color1 : EngineP.jones (12 : ZMod 113) PlatSources.p811 1 = 103 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 1 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color1
end JonesRec.Ore.Check.K811.Jones113.Color1Table
