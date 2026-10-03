import JonesRec.Engine.Plat.TableCertificate
import JonesRec.Ore.Check.K811.Jones113Prelude
-- Untrusted table proposal SHA256 e44ce407a746bbbf8d63e034d134947b3a4d3a6e03ae3f67cccd8dee1ae926f2; every equality below is checked.
namespace JonesRec.Ore.Check.K811.Jones113.Color9Table
open JonesRec.Engine.Plat
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def table0 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 1), ([0,9,2,9,0], 0), ([0,9,4,9,0], 0), ([0,9,6,9,0], 0), ([0,9,8,9,0], 0), ([0,9,10,9,0], 0), ([0,9,12,9,0], 0), ([0,9,14,9,0], 0), ([0,9,16,9,0], 0), ([0,9,18,9,0], 0)]
def table1 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 60), ([0,9,2,9,0], 81), ([0,9,4,9,0], 64), ([0,9,6,9,0], 78), ([0,9,8,9,0], 37), ([0,9,10,9,0], 65), ([0,9,12,9,0], 85), ([0,9,14,9,0], 84), ([0,9,16,9,0], 36), ([0,9,18,9,0], 70)]
def table2 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 80), ([0,9,2,9,0], 80), ([0,9,4,9,0], 100), ([0,9,6,9,0], 99), ([0,9,8,9,0], 5), ([0,9,10,9,0], 46), ([0,9,12,9,0], 21), ([0,9,14,9,0], 37), ([0,9,16,9,0], 111), ([0,9,18,9,0], 46)]
def table3 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 22), ([0,9,2,9,0], 69), ([0,9,4,9,0], 107), ([0,9,6,9,0], 43), ([0,9,8,9,0], 52), ([0,9,10,9,0], 14), ([0,9,12,9,0], 97), ([0,9,14,9,0], 100), ([0,9,16,9,0], 40), ([0,9,18,9,0], 56)]
def table4 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 55), ([0,9,2,9,0], 42), ([0,9,4,9,0], 19), ([0,9,6,9,0], 48), ([0,9,8,9,0], 76), ([0,9,10,9,0], 40), ([0,9,12,9,0], 88), ([0,9,14,9,0], 108), ([0,9,16,9,0], 39), ([0,9,18,9,0], 94)]
def table5 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 27), ([0,9,2,9,0], 6), ([0,9,4,9,0], 21), ([0,9,6,9,0], 77), ([0,9,8,9,0], 104), ([0,9,10,9,0], 100), ([0,9,12,9,0], 95), ([0,9,14,9,0], 10), ([0,9,16,9,0], 87), ([0,9,18,9,0], 21)]
def table6 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 95), ([0,9,2,9,0], 8), ([0,9,4,9,0], 1), ([0,9,6,9,0], 46), ([0,9,8,9,0], 42), ([0,9,10,9,0], 55), ([0,9,12,9,0], 46), ([0,9,14,9,0], 82), ([0,9,16,9,0], 68), ([0,9,18,9,0], 1)]
def table7 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 12), ([0,9,2,9,0], 86), ([0,9,4,9,0], 70), ([0,9,6,9,0], 4), ([0,9,8,9,0], 30), ([0,9,10,9,0], 2), ([0,9,12,9,0], 8), ([0,9,14,9,0], 17), ([0,9,16,9,0], 109), ([0,9,18,9,0], 70)]
def table8 : List (List ℕ × ZMod 113) := [([0,9,0,9,0], 1), ([0,9,2,9,0], 81), ([0,9,4,9,0], 8), ([0,9,6,9,0], 70), ([0,9,8,9,0], 57), ([0,9,10,9,0], 49), ([0,9,12,9,0], 9), ([0,9,14,9,0], 22), ([0,9,16,9,0], 61), ([0,9,18,9,0], 78)]
theorem initial : listTab (paths 9 (2 * PlatSources.p811.b))
    (cupVec (12 : ZMod 113) 9 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by
  decide +kernel
theorem transition0 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table0 (2 : ℤ) = table1 := by
  decide +kernel
theorem transition1 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table1 (2 : ℤ) = table2 := by
  decide +kernel
theorem transition2 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table2 (-1 : ℤ) = table3 := by
  decide +kernel
theorem transition3 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table3 (2 : ℤ) = table4 := by
  decide +kernel
theorem transition4 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table4 (2 : ℤ) = table5 := by
  decide +kernel
theorem transition5 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table5 (-1 : ℤ) = table6 := by
  decide +kernel
theorem transition6 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table6 (-1 : ℤ) = table7 := by
  decide +kernel
theorem transition7 : stepList (12 : ZMod 113) 9
    (paths 9 (2 * PlatSources.p811.b)) table7 (2 : ℤ) = table8 := by
  decide +kernel
theorem replay : TableReplay (12 : ZMod 113) 9 (paths 9 (2 * PlatSources.p811.b))
    PlatSources.p811.word
    (listTab (paths 9 (2 * PlatSources.p811.b))
      (cupVec (12 : ZMod 113) 9 (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by
  rw [initial]
  exact TableReplay.cons transition0 (TableReplay.cons transition1 (TableReplay.cons transition2 (TableReplay.cons transition3 (TableReplay.cons transition4 (TableReplay.cons transition5 (TableReplay.cons transition6 (TableReplay.cons transition7 (TableReplay.nil table8))))))))
theorem engine_color9 : EngineP.jones (12 : ZMod 113) PlatSources.p811 9 = 108 := by
  unfold EngineP.jones EngineP.closure
  rw [closureP_of_tableReplay (12 : ZMod 113) 9 (2 * PlatSources.p811.b)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)
    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)
    PlatSources.p811.word table8 replay]
  decide +kernel
#print axioms engine_color9
end JonesRec.Ore.Check.K811.Jones113.Color9Table
