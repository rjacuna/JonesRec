/-
# Running the specification

The `#eval`s that `skein/test_lean_engine.py` reads.  Kept out of the library build on purpose: `lake build` checks
the theorems and takes a minute; this file computes numbers and is run only by the test.  Over `ZMod 65537` at
`A = 2376`, the first Kauffman point the Python engine draws for that prime.
-/
import JonesRec.Engine.Algorithm

namespace JonesRec.Engine

open Matrix

section Check

abbrev P : ℕ := 65537
instance : Fact (Nat.Prime P) := ⟨by norm_num⟩

def A0 : ZMod P := 2376

/-- A matrix as nested lists, for printing. -/
def toLists {B : ℕ} (t : Tbl (ZMod P) B) : List (List (ZMod P)) :=
  (List.finRange B).map fun i => (List.finRange B).map fun k => t[i][k]

#eval ("qint 1..6", (List.range 6).map fun n => qint A0 (n + 1))
#eval ("qfact 0..5", (List.range 6).map fun n => qfact A0 n)
#eval ("Delta 0..5", (List.range 6).map fun n => loop A0 n)
#eval ("theta", [(2,2,2), (4,2,2), (4,4,4), (6,4,2), (3,3,4), (3,5,2), (1,1,0), (2,0,2)].map
  fun t => (t, theta A0 t.1 t.2.1 t.2.2))
#eval ("tet", [(2,2,2,2,2,2), (2,2,0,2,2,2), (4,2,2,2,2,4), (3,3,2,3,3,4), (2,4,2,2,2,4), (3,5,2,3,3,4)].map
  fun (a, b, e, c, d, f) => tet A0 a b e c d f)
#eval ("recouple", [(2,2,2,2,2,2), (2,2,0,2,2,2), (2,2,2,2,2,0), (3,3,2,3,3,4), (2,2,4,2,4,2), (3,3,0,3,5,2)].map
  fun (a, b, i, c, d, j) => recouple A0 a b i c d j)
#eval ("twist", [(2,2,true), (2,2,false), (2,0,true), (3,4,true), (3,2,false), (1,0,true)].map
  fun (n, c, s) => twist A0 n n c s)
#eval ("sixj direct n=2 j=2", channels 2 2, toLists (directTbl A0 2 2))
#eval ("sixj rec    n=3 j=3", channels 3 3, toLists (sixjRecTbl A0 3 3))
#eval ("sixj direct n=3 j=3", toLists (directTbl A0 3 3))
#eval ("sixj rec    n=3 j=5", channels 3 5, toLists (sixjRecTbl A0 3 5))
#eval ("sixj rec    n=4 j=4", channels 4 4, toLists (sixjRecTbl A0 4 4))
#eval ("closure 4_1", (List.range 4).map fun n => closureEval A0 [1, -2, 1, -2] n)
#eval ("J/[N] 4_1 N=1..5", (List.range 5).map fun n => jonesEval A0 [1, -2, 1, -2] n)
#eval ("J/[N] 8_5 N=1..5", (List.range 5).map fun n => jonesEval A0 [-1, 2, 2, 2, -1, 2, 2, 2] n)
#eval ("J/[N] 3_1s N=1..5", (List.range 5).map fun n => jonesEval A0 [1, 1, 1, 2] n)

end Check

end JonesRec.Engine
