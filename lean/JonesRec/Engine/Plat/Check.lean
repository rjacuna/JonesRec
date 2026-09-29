/-
# Running the plat engine

The `#eval`s `skein/test_lean_engine.py` reads, for the general plat engine of `Engine/Plat/Algorithm.lean`: it
compares the closures and `J(N)/[N]` below with the dense and both sparse Python plat engines at the same point, the
plat data with `plat_traverse` / `plat_writhe_general` / `is_plat_knot`, and `platGenOrder` with the Python point
filter `generic_K` (and it evaluates `EngineP.jones` at further points, among them points where `q` has order
`platGenOrder b n ± 1`, in a temporary Lean file of its own).  Kept out of the library build on purpose, as
`Engine/Check.lean` is: this file computes numbers.  Over `ZMod 65537` at `A = 2376`, the first Kauffman point the
Python engine draws for that prime.

* `EngineP.jones` (`J(N)/[N]`, `N = n + 1`) and the raw closure `EngineP.closure` on `4_1` as a 4-plat, `9_42` as a
  6-plat (its stored bridge presentation), `8_5` as the nested 6-plat of its 3-braid, and `6_1` as the nested 8-plat
  of the 4-braid `[1, 1, 2, -1, -3, 2, -3]`.  The first and third are also compared here with the certified
  3-strand engine `Engine.jonesEval` on the 3-braids `[1, -2, 1, -2]` and `[-1, 2, 2, 2, -1, 2, 2, 2]`.
* The plat data of `Data.lean` (components, writhe, antiparallel letters, circles of the pairings, knot test) on the
  stored bridge presentations and on random plats, with the values `plat_traverse` / `plat_writhe_general` give.
* `platGenOrder b n` for `b = 1..6`, `n = 0..6`, against the largest `[k]` the engine divides by, recomputed by
  walking the engine's own loops (`Div` below): exactly over the admissible paths where there are few, and over
  the label triples the paths allow (a superset of what the paths meet) for all `b ≤ 6`, `n ≤ 6`.
-/
import JonesRec.Engine.Plat.Algorithm

namespace JonesRec.Engine.Plat

section Check

abbrev P : ℕ := 65537
instance : Fact (Nat.Prime P) := ⟨by norm_num⟩

def A0 : ZMod P := 2376

def fourOne : Plat := ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩
def nineFortyTwo : Plat :=
  ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩
def eightFive : Plat := ofBraid 3 [-1, 2, 2, 2, -1, 2, 2, 2]
def sixOne : Plat := ofBraid 4 [1, 1, 2, -1, -3, 2, -3]

#eval ("plats are knots", decide (IsPlatKnot fourOne), decide (IsPlatKnot nineFortyTwo),
  decide (IsPlatKnot eightFive), decide (IsPlatKnot sixOne))
#eval ("plat writhes", platWrithe fourOne, platWrithe nineFortyTwo, platWrithe eightFive, platWrithe sixOne)

#eval ("EngineP closure 4_1 4-plat n=0..4", (List.range 5).map fun n => EngineP.closure A0 fourOne n)
#eval ("EngineP J/[N] 4_1 4-plat N=1..5", (List.range 5).map fun n => EngineP.jones A0 fourOne n)
#eval ("Engine J/[N] 4_1 3-braid N=1..5", (List.range 5).map fun n => Engine.jonesEval A0 [1, -2, 1, -2] n)
#eval ("EngineP closure 8_5 nested n=0..3", (List.range 4).map fun n => EngineP.closure A0 eightFive n)
#eval ("EngineP J/[N] 8_5 nested N=1..4", (List.range 4).map fun n => EngineP.jones A0 eightFive n)
#eval ("Engine J/[N] 8_5 3-braid N=1..4", (List.range 4).map fun n =>
  Engine.jonesEval A0 [-1, 2, 2, 2, -1, 2, 2, 2] n)
#eval ("EngineP closure 9_42 6-plat n=0..3", (List.range 4).map fun n => EngineP.closure A0 nineFortyTwo n)
#eval ("EngineP J/[N] 9_42 6-plat N=1..4", (List.range 4).map fun n => EngineP.jones A0 nineFortyTwo n)
#eval ("EngineP closure 6_1 nested n=0..2", (List.range 3).map fun n => EngineP.closure A0 sixOne n)
#eval ("EngineP J/[N] 6_1 nested N=1..3", (List.range 3).map fun n => EngineP.jones A0 sixOne n)

/-! ### Plat data against `plat_traverse` (stored presentations, then random plats) -/

/-- `(name, plat, components, writhe, antiparallel letters, circles of the pairings, knot)` as the Python computes
them. -/
def refs : List (String × Plat × ℕ × ℤ × ℕ × ℕ × Bool) := [
  ("8_15", ⟨3, [-3, -5, -3, 2, -1, 2, -3, -3], [(1, 6), (2, 3), (4, 5)], [(1, 6), (2, 3), (4, 5)]⟩, 1, -8, 2, 3, true),
  ("8_5", ⟨3, [-1, 2, -3, 2, 4, -5, 4, 4], [(1, 6), (2, 3), (4, 5)], [(1, 6), (2, 5), (3, 4)]⟩, 1, 4, 3, 2, true),
  ("9_22", ⟨3, [2, 4, 2, -5, -1, 2, -3, 4, 4], [(1, 6), (2, 5), (3, 4)], [(1, 6), (2, 5), (3, 4)]⟩, 1, 1, 3, 3, true),
  ("9_24", ⟨3, [-4, 3, -4, 5, -4, 3, 3, -2, 1], [(1, 6), (2, 5), (3, 4)], [(1, 6), (2, 5), (3, 4)]⟩, 1, -1, 5, 3, true),
  ("9_42", ⟨3, [1, -4, -3, 5, -3, -4, -4, 3, -2], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩, 1, 1, 4, 2,
    true),
  ("K14n1", ⟨4, [-6, 5, -7, -4, 3, 2, -1, -3, 2, -4, 3, 3, -4, 5], [(1, 8), (2, 7), (3, 6), (4, 5)],
    [(1, 8), (2, 7), (3, 6), (4, 5)]⟩, 1, -2, 7, 4, true),
  ("4_1_4plat", ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩, 1, 0, 3, 2, true),
  ("8_5_nested", ⟨3, [-1, 2, 2, 2, -1, 2, 2, 2], [(1, 6), (2, 5), (3, 4)], [(1, 6), (2, 5), (3, 4)]⟩, 1, 4, 0, 3,
    true),
  ("6_1_nested", ⟨4, [1, 1, 2, -1, -3, 2, -3], [(1, 8), (2, 7), (3, 6), (4, 5)], [(1, 8), (2, 7), (3, 6), (4, 5)]⟩,
    1, 1, 0, 4, true),
  ("rand0", ⟨3, [-1, 5], [(1, 4), (2, 3), (5, 6)], [(1, 4), (2, 3), (5, 6)]⟩, 2, -2, 1, 3, false),
  ("rand1", ⟨1, [-1], [(1, 2)], [(1, 2)]⟩, 1, 1, 1, 1, true),
  ("rand2", ⟨1, [-1, 1, 1, 1, 1, -1, 1, -1], [(1, 2)], [(1, 2)]⟩, 1, -2, 8, 1, true),
  ("rand3", ⟨3, [5], [(1, 4), (2, 3), (5, 6)], [(1, 2), (3, 4), (5, 6)]⟩, 2, -1, 1, 2, false),
  ("rand4", ⟨4, [-5, -3, -2, 6, 1], [(1, 2), (3, 4), (5, 8), (6, 7)], [(1, 2), (3, 6), (4, 5), (7, 8)]⟩, 2, 1, 3, 2,
    false),
  ("rand8", ⟨4, [-2, -7, -6, -3, -2, 1], [(1, 4), (2, 3), (5, 8), (6, 7)], [(1, 2), (3, 6), (4, 5), (7, 8)]⟩, 3, 0,
    4, 1, false),
  ("rand9", ⟨2, [-1, 2, -3, -1], [(1, 4), (2, 3)], [(1, 4), (2, 3)]⟩, 1, 0, 3, 2, true),
  ("rand10", ⟨4, [4, -1, 1, 4, 1, -5], [(1, 2), (3, 4), (5, 6), (7, 8)], [(1, 2), (3, 4), (5, 6), (7, 8)]⟩, 4, -2, 6,
    4, false)]

#eval ("plat data mismatches", (refs.filter fun (_, P, c, wr, a, c0, kn) =>
  !(platComponents P == c && platWrithe P == wr && platAnti P == a && loopsBT P == c0 &&
    decide (IsPlatKnot P) == kn)).map (·.1))
#eval ("plat data (name, b, word, bottom, top, components, writhe, antiparallel, circles, knot)",
  refs.map fun (nm, P, _) => (nm, P.b, P.word, P.bot, P.top, platComponents P, platWrithe P, platAnti P, loopsBT P,
    decide (IsPlatKnot P)))

/-! ### The largest `[k]` the engine divides by -/

namespace Div

/-- Theta net `θ(a,b,c)` computed: its denominators `[a]! [b]! [c]!`. -/
def thetaIn (a b c : ℕ) : ℕ := max a (max b c)

/-- Divided by: also its numerator `[(a+b+c)/2 + 1]!`. -/
def thetaDiv (a b c : ℕ) : ℕ := max (thetaIn a b c) ((a + b + c) / 2 + 1)

/-- Divided by `Δ_c = ±[c + 1]`. -/
def loopDiv (c : ℕ) : ℕ := c + 1

/-- `Engine.tet` computed: the inverted factorials `[v]!` of its labels and `[k − u]!`, `[v − k]!` of its sum. -/
def tetIn (a b e c d f : ℕ) : ℕ :=
  let ai : List ℕ := [(a + d + e) / 2, (b + c + e) / 2, (a + b + f) / 2, (c + d + f) / 2]
  let bj : List ℕ := [(b + d + e + f) / 2, (a + c + e + f) / 2, (a + b + c + d) / 2]
  let m := ai.foldl max 0
  let M := bj.foldl min ((a + b + c + d) / 2)
  (([a, b, c, d, e, f] ++ ((List.range (M + 1 - m)).map (m + ·)).flatMap fun k =>
    ai.map (k - ·) ++ bj.map (· - k)).foldl max 0)

/-- `Engine.recouple` computed: its tetrahedron and the two theta nets it divides by. -/
def recoupleIn (a b i c d j : ℕ) : ℕ :=
  if Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j then
    max (tetIn a d i c b j) (max (thetaDiv a d j) (thetaDiv b c j))
  else 0

def wEIdx (x n z e : ℕ) : ℕ := max (thetaIn x e z) (max (thetaIn n n e) (loopDiv e))
def dYIdx (x n z y : ℕ) : ℕ := max (thetaDiv x n y) (thetaDiv y n z)

/-- `blk A x n z pos y y'` computed. -/
def blkIdx (x n z y y' : ℕ) : ℕ :=
  ((chE x n z).map fun e => max (recoupleIn x n y n z e) (max (wEIdx x n z e)
    (max (recoupleIn x n y' n z e) (dYIdx x n z y')))).foldl max 0

def cupAmpIdx (n x y : ℕ) : ℕ := max (wEIdx x n x 0) (max (recoupleIn x n y n x 0) (dYIdx x n x y))

def cupVecIdx (n : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | m :: plan, p =>
    if lab p (m + 2) = lab p m then max (cupAmpIdx n (lab p m) (lab p (m + 1))) (cupVecIdx n plan (delPath m p))
    else 0

def metricIdx (n L : ℕ) (p : List ℕ) : ℕ :=
  ((List.range L).map fun m => max (thetaIn (lab p m) n (lab p (m + 1))) (loopDiv (lab p (m + 1)))).foldl max 0

/-- One letter on every path, as `letterStep` / `blkTab` evaluate it. -/
def letterIdx (n : ℕ) (S : List (List ℕ)) (j : ℕ) : ℕ :=
  (S.map fun p => ((chY (lab p (j - 1)) n (lab p (j + 1))).map fun y =>
    blkIdx (lab p (j - 1)) n (lab p (j + 1)) y (lab p j)).foldl max 0).foldl max 0

/-- **Exact**: the largest `[k]` `EngineP.jones` divides by on a plat, walking its loops over the paths
(`[1]` for `A² − A⁻²` inside every `[k]`, `[n + 1]` for the normalisation). -/
def overPaths (b n : ℕ) (w : List ℕ) (bot top : List ℕ) : ℕ :=
  let S := paths n (2 * b)
  [1, n + 1, (S.map fun p => max (cupVecIdx n bot p) (max (cupVecIdx n top p) (metricIdx n (2 * b) p))).foldl max 0,
    (w.map (letterIdx n S)).foldl max 0].foldl max 0

/-- The labels a path of `L` cables allows at index `m`: `c ≡ m·n (mod 2)`, `c ≤ min(m, L − m)·n`. -/
def labs (n L m : ℕ) : List ℕ := (List.range (min m (L - m) * n + 1)).filter fun c => c % 2 = (m * n) % 2

/-- **Over label triples**: the same quantities over every label triple `(x, y', z)` at indices `j − 1, j, j + 1`
of `2b` cables with `(x, n, y')`, `(y', n, z)` admissible, every adjacent pair of the metric, and every cup peel
of every plan on `2, 4, …, 2b` cables.  The paths meet a subset of these, so this bounds `overPaths` above. -/
def overTriples (b n : ℕ) : ℕ :=
  let L := 2 * b
  let metr := ((List.range L).flatMap fun m => (labs n L m).flatMap fun c => ((labs n L (m + 1)).filter
    fun c' => Engine.adm c n c').map fun c' => max (thetaIn c n c') (loopDiv c'))
  let lett := ((List.range (L - 1)).map (· + 1)).flatMap fun j => (labs n L (j - 1)).flatMap fun x =>
    (labs n L (j + 1)).flatMap fun z => ((chY x n z).filter fun y' => y' ≤ min j (L - j) * n).flatMap fun y' =>
      (chY x n z).map fun y => blkIdx x n z y y'
  let cups := ((List.range b).map (· + 1)).flatMap fun b' => (List.range (2 * b' - 1)).flatMap fun m =>
    (labs n (2 * b') m).flatMap fun x => ((labs n (2 * b') (m + 1)).filter fun y => Engine.adm x n y).map
      fun y => cupAmpIdx n x y
  ([1, n + 1] ++ metr ++ lett ++ cups).foldl max 0

end Div

/-- Every letter of `2b` cables once. -/
def allLetters (b : ℕ) : List ℕ := (List.range (2 * b - 1)).map (· + 1)

#eval ("platGenOrder b=1..6 n=0..6", (List.range 6).map fun b => (List.range 7).map fun n => platGenOrder (b + 1) n)
#eval ("divisor walk over label triples b=1..6 n=0..6",
  (List.range 6).map fun b => (List.range 7).map fun n => Div.overTriples (b + 1) n)
#eval ("divisor walk over paths, nested and adjacent plans, all letters (b, n, exact, platGenOrder)",
  ([(1, 0), (1, 3), (1, 6), (2, 0), (2, 1), (2, 3), (2, 6), (3, 0), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 3),
    (5, 1), (5, 2), (6, 1)] : List (ℕ × ℕ)).map fun (b, n) =>
      (b, n, max (Div.overPaths b n (allLetters b) (nestedPlan b) (nestedPlan b))
        (Div.overPaths b n (allLetters b) (List.replicate b 0) (List.replicate b 0)), platGenOrder b n))

end Check

end JonesRec.Engine.Plat
