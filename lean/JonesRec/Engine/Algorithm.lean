/-
# The engine's per-colour computation, as an executable specification

Everything `skein/modjones.py` does to produce one colour of `J_K(N)/[N]` at a point, written as Lean functions over
a field `K` with a chosen `A : K`: quantum integers and factorials, loop values, theta nets and tetrahedra by the
Kauffman–Lins formulas, the recoupling coefficients, the twist eigenvalues, the 6j tables — directly and by the row
recurrence — the braid generators, the Markov closure and the normalisation to `J(N)/[N]`.

Two things follow from having it in this form.

* The optimisations the engine makes are theorems here, not tests: `sixjRec_eq` (the recurrence-built table IS the
  direct table, under the tridiagonality assumption), `SigmaPower.sigma_pow` (σ₂ to any power in one product) and
  `TraceWord.traceWord_runs` (the runs-based trace is the trace).
* It runs.  `JonesRec/Engine/Check.lean` — deliberately outside the library build, so that `lake build` is proofs
  only — evaluates all of it over `ZMod 65537` at a concrete `A`, and `skein/test_lean_engine.py` compares the
  numbers with the Python engine at the same prime and point.  Nothing here depends on that evaluation: the
  theorems are checked when this file elaborates.  The evaluation serves a different claim, that the Python IS this
  algorithm — which no theorem can reach, since there is no Lean semantics of numpy.  The definitions are written
  to mirror the Python line for line so that the correspondence can be audited by reading; the test checks the
  audit.  It is evidence, not proof, and that is as strong as "implements" gets without a verified compiler.
-/
import JonesRec.Engine.RowRecurrence
import JonesRec.Engine.SigmaPower
import JonesRec.Engine.TraceWord
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

namespace JonesRec.Engine

open Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- The quantum integer `[n] = (A^{2n} - A^{-2n}) / (A^2 - A^{-2})`, as the engine writes it. -/
def qint (A : K) (n : ℕ) : K :=
  (A ^ ((2 * n : ℕ) : ℤ) - A ^ (-((2 * n : ℕ) : ℤ))) / (A ^ (2 : ℤ) - A ^ (-2 : ℤ))

/-- `[n]! = [1][2]⋯[n]`. -/
def qfact (A : K) : ℕ → K
  | 0 => 1
  | n + 1 => qfact A n * qint A (n + 1)

/-- The loop value `Δ_n = (-1)^n [n+1]`. -/
def loop (A : K) (n : ℕ) : K := (-1) ^ n * qint A (n + 1)

/-- Admissibility of a label triple: even sum and the triangle inequalities. -/
def adm (a b c : ℕ) : Bool := (a + b + c) % 2 == 0 && a ≤ b + c && b ≤ a + c && c ≤ a + b

/-- The theta net `θ(a, b, c)`. -/
def theta (A : K) (a b c : ℕ) : K :=
  let m := (a + b - c) / 2
  let n := (b + c - a) / 2
  let q := (a + c - b) / 2
  (-1) ^ (m + n + q) * qfact A (m + n + q + 1) * qfact A m * qfact A n * qfact A q
    / (qfact A (m + n) * qfact A (n + q) * qfact A (m + q))

/-- The Kauffman–Lins tetrahedron `Tet[a b e; c d f]`, faces `(a,d,e), (b,c,e), (a,b,f), (c,d,f)`. -/
def tet (A : K) (a b e c d f : ℕ) : K :=
  let ai : List ℕ := [(a + d + e) / 2, (b + c + e) / 2, (a + b + f) / 2, (c + d + f) / 2]
  let bj : List ℕ := [(b + d + e + f) / 2, (a + c + e + f) / 2, (a + b + c + d) / 2]
  let m := ai.foldl max 0
  let M := bj.foldl min ((a + b + c + d) / 2)
  let I := (bj.map fun v => (ai.map fun u => qfact A (v - u)).prod).prod
  let Ez := ([a, b, c, d, e, f].map fun v => (qfact A v)⁻¹).prod
  let s := ((List.range (M + 1 - m)).map fun t =>
    let k := m + t
    (-1) ^ k * qfact A (k + 1) * (ai.map fun u => (qfact A (k - u))⁻¹).prod
      * (bj.map fun v => (qfact A (v - k))⁻¹).prod).sum
  I * Ez * s

/-- `{a b i; c d j} = Tet[a d i; c b j] Δ_j / (θ(a,d,j) θ(b,c,j))`, zero unless every face is admissible. -/
def recouple (A : K) (a b i c d j : ℕ) : K :=
  if adm a b i && adm c d i && adm a d j && adm b c j then
    tet A a d i c b j * loop A j / (theta A a d j * theta A b c j)
  else 0

/-- The twist eigenvalue of a crossing of `a`- and `b`-coloured strands in channel `c`:
`(-1)^{(a+b-c)/2} A^{±(c(c+2) - a(a+2) - b(b+2))/2}`. -/
def twist (A : K) (a b c : ℕ) (pos : Bool) : K :=
  let e : ℤ := ((c * (c + 2) : ℕ) : ℤ) - ((a * (a + 2) : ℕ) : ℤ) - ((b * (b + 2) : ℕ) : ℤ)
  (-1) ^ ((a + b - c) / 2) * A ^ (if pos then e / 2 else -(e / 2))

/-- The Casimir eigenvalue on channel `e`: `x(e) = A^{2e+2} + A^{-2e-2}`. -/
def casimir (A : K) (e : ℕ) : K := A ^ ((2 * e + 2 : ℕ) : ℤ) + A ^ (-((2 * e + 2 : ℕ) : ℤ))

/-- The fusion channels of two `n`-strands under total label `j`: even labels `c ≤ 2n` with `(c, n, j)` admissible.
The same list indexes the `e`-basis, `adm` being symmetric. -/
def channels (n j : ℕ) : List ℕ := ((List.range (n + 1)).map (2 * ·)).filter fun c => adm c n j

/-- Basis size. -/
abbrev dim (n j : ℕ) : ℕ := (channels n j).length

/-- The 6j table `U[c, e] = {n n c; n j e}`, entry by entry. -/
def sixjDirect (A : K) (n j : ℕ) : Matrix (Fin (dim n j)) (Fin (dim n j)) K :=
  Matrix.of fun i k => recouple A n n ((channels n j).get i) n j ((channels n j).get k)

/-- The same table as rows indexed by `ℕ`, zero past the last channel: what the row recurrence is fed. -/
def sixjRow (A : K) (n j : ℕ) (r : ℕ) (k : Fin (dim n j)) : K :=
  if hr : r < dim n j then recouple A n n ((channels n j).get ⟨r, hr⟩) n j ((channels n j).get k) else 0

/-- The Casimir eigenvalues on the columns. -/
def casimirVec (A : K) (n j : ℕ) (k : Fin (dim n j)) : K := casimir A ((channels n j).get k)

/-- The 6j table by the row recurrence, exactly as `sixj_rows_fast`: two direct rows, Cramer coefficients from the
first three columns, verification on the last, direct rows on any failure; and entirely direct when there are
fewer than four channels. -/
def sixjRec (A : K) (n j : ℕ) : Matrix (Fin (dim n j)) (Fin (dim n j)) K :=
  if h : 4 ≤ dim n j then
    Matrix.of fun i k =>
      RowRecurrence.rowsRec (sixjRow A n j) (casimirVec A n j)
        ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] ⟨dim n j - 1, by omega⟩ i.val k
  else sixjDirect A n j

/-- **The tridiagonality hypothesis** for one table: column-independent three-term coefficients in the row label.
This is the one published fact of Kauffman–Lins theory the construction rests on. -/
def Tridiag (A : K) (n j : ℕ) : Prop :=
  ∃ α β γ : ℕ → K, ∀ r k, casimirVec A n j k * sixjRow A n j (r + 1) k
    = α r * sixjRow A n j (r + 2) k + β r * sixjRow A n j (r + 1) k + γ r * sixjRow A n j r k

/-- **The recurrence-built table is the direct table**, under tridiagonality. -/
theorem sixjRec_eq (A : K) (n j : ℕ) (h : Tridiag A n j) : sixjRec A n j = sixjDirect A n j := by
  obtain ⟨α, β, γ, hrec⟩ := h
  unfold sixjRec
  split_ifs with h4
  · ext i k
    simp only [Matrix.of_apply]
    rw [RowRecurrence.rowsRec_eq _ _ _ _ α β γ hrec]
    simp [sixjRow, sixjDirect, i.isLt]
  · rfl

/-- `D2[c] = Δ_c / (θ(n,n,c) θ(n,j,c))`. -/
def normD (A : K) (n j : ℕ) (i : Fin (dim n j)) : K :=
  let c := (channels n j).get i
  loop A c / (theta A n n c * theta A n j c)

/-- `g[e] = θ(n,j,e) θ(n,n,e) / Δ_e`. -/
def normG (A : K) (n j : ℕ) (k : Fin (dim n j)) : K :=
  let e := (channels n j).get k
  theta A n j e * theta A n n e / loop A e

/-- The twist eigenvalues on the channels. -/
def twistVec (A : K) (n j : ℕ) (pos : Bool) (i : Fin (dim n j)) : K :=
  twist A n n ((channels n j).get i) pos

/-- `ρ_j(σ₁) = ρ_j(σ₃)`: diagonal on the fusion channel. -/
def sigma1 (A : K) (n j : ℕ) (pos : Bool) : Matrix (Fin (dim n j)) (Fin (dim n j)) K :=
  diagonal (twistVec A n j pos)

/-- `ρ_j(σ₂) = U diag(tw · g) Uᵀ diag(D2)`, with the recurrence-built table. -/
def sigma2 (A : K) (n j : ℕ) (pos : Bool) : Matrix (Fin (dim n j)) (Fin (dim n j)) K :=
  SigmaPower.sigma (sixjRec A n j) (normD A n j) (normG A n j) (twistVec A n j pos)

/-- A braid letter `±1, ±2, ±3` as a matrix. -/
def rho (A : K) (n j : ℕ) (letter : ℤ) : Matrix (Fin (dim n j)) (Fin (dim n j)) K :=
  if letter.natAbs = 2 then sigma2 A n j (0 < letter) else sigma1 A n j (0 < letter)

/-- The total labels of three `n`-strands: `j ≡ 3n (mod 2)`, `j ≤ 3n`. -/
def totals (n : ℕ) : List ℕ := (List.range (3 * n + 1)).filter fun j => j % 2 = (3 * n) % 2

/-- `Σ_j Δ_j tr ρ_j(word)`: the Markov closure of a 3-braid word at colour `n`. -/
def closure (A : K) (word : List ℤ) (n : ℕ) : K :=
  ((totals n).map fun j => loop A j * trace (word.map (rho A n j)).prod).sum

/-- The writhe of a braid word. -/
def writhe (word : List ℤ) : ℤ := (word.map fun l => if 0 < l then (1 : ℤ) else -1).sum

/-- `J_K(N)/[N]` at the point, `N = n + 1`: the closure, times the framing factor `A^{-w n(n+2)}` and the sign
`(-1)^{n(w+1)}`, divided by `[N]` — `jones_at_points`, line for line. -/
def jones (A : K) (word : List ℤ) (n : ℕ) : K :=
  let w := writhe word
  let J := closure A word n * A ^ (-(w * n * (n + 2)))
  let J := if ((n : ℤ) * (w + 1)) % 2 = 0 then J else -J
  J / qint A (n + 1)

/-! ### Evaluation

A `Matrix` is a function, so a product of matrices is evaluated lazily — entry by entry, recursively — and the trace
of an eight-letter word would cost `B^8` entry evaluations per trace entry, each re-deriving the 6j table.  The
evaluators below therefore carry every matrix as a **value**, `Tbl`, materialised once by `toTbl` and read back by
`ofTbl`.  Two facts about Lean's compiler shape this layer, and both were measured before it was written:
a definition whose body is `let t := …; fun i k => …` is eta-expanded and re-evaluates the `let` on EVERY call,
so a table must be an explicit argument, never a captured `let`; and a definition returning a function type is
likewise expanded, so anything expensive must be computed in a definition returning a value.  Propositionally
`ofTbl ∘ toTbl` is the identity, which is all the theorems need, and each evaluator is proved equal to the
definition it evaluates. -/
section Eval

/-- A matrix as rows of vectors: the materialised form. -/
abbrev Tbl (K : Type*) (B : ℕ) := Vector (Vector K B) B

/-- Evaluate every entry once. -/
def toTbl {B : ℕ} (M : Matrix (Fin B) (Fin B) K) : Tbl K B :=
  Vector.ofFn fun i => Vector.ofFn fun k => M i k

/-- Read a table as a matrix: each entry one lookup. -/
def ofTbl {B : ℕ} (t : Tbl K B) : Matrix (Fin B) (Fin B) K := fun i k => t[i][k]

theorem ofTbl_toTbl {B : ℕ} (M : Matrix (Fin B) (Fin B) K) : ofTbl (toTbl M) = M := by
  ext i k; simp [ofTbl, toTbl]

/-- A product with the result materialised. -/
def mulTbl {B : ℕ} (a b : Tbl K B) : Tbl K B := toTbl (ofTbl a * ofTbl b)

theorem ofTbl_mulTbl {B : ℕ} (a b : Tbl K B) : ofTbl (mulTbl a b) = ofTbl a * ofTbl b := by
  simp [mulTbl, ofTbl_toTbl]

/-- The direct 6j values as a table, computed once: what the recurrence reads. -/
def directTbl (A : K) (n j : ℕ) : Tbl K (dim n j) := toTbl (sixjDirect A n j)

/-- The recurrence-built table, materialised, reading its direct values from `directTbl`. -/
def sixjRecTbl (A : K) (n j : ℕ) : Tbl K (dim n j) :=
  if h : 4 ≤ dim n j then
    let t := directTbl A n j
    let d : ℕ → Fin (dim n j) → K := fun r e => if hr : r < dim n j then ofTbl t ⟨r, hr⟩ e else 0
    toTbl (Matrix.of fun i k =>
      RowRecurrence.rowsRec d (casimirVec A n j)
        ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] ⟨dim n j - 1, by omega⟩ i.val k)
  else directTbl A n j

theorem sixjRecTbl_eq (A : K) (n j : ℕ) : ofTbl (sixjRecTbl A n j) = sixjRec A n j := by
  have hd : (fun r e => if hr : r < dim n j then ofTbl (directTbl A n j) ⟨r, hr⟩ e else 0) = sixjRow A n j := by
    funext r e
    simp only [directTbl, ofTbl_toTbl, sixjRow, sixjDirect, Matrix.of_apply]
  unfold sixjRecTbl sixjRec
  split_ifs with h
  · simp only [ofTbl_toTbl]
    rw [hd]
  · simp [directTbl, ofTbl_toTbl]

/-- `σ₂` with the table and the product materialised. -/
def sigma2Tbl (A : K) (n j : ℕ) (pos : Bool) : Tbl K (dim n j) :=
  let U := sixjRecTbl A n j
  toTbl (SigmaPower.sigma (ofTbl U) (normD A n j) (normG A n j) (twistVec A n j pos))

theorem sigma2Tbl_eq (A : K) (n j : ℕ) (pos : Bool) : ofTbl (sigma2Tbl A n j pos) = sigma2 A n j pos := by
  simp only [sigma2Tbl, sigma2, ofTbl_toTbl, sixjRecTbl_eq]

/-- The four generator matrices, chosen by letter, are `rho`. -/
theorem gen_eq (A : K) (n j : ℕ) (l : ℤ) :
    (if l.natAbs = 2 then (if 0 < l then sigma2 A n j true else sigma2 A n j false)
      else (if 0 < l then sigma1 A n j true else sigma1 A n j false)) = rho A n j l := by
  simp only [rho]
  by_cases h2 : l.natAbs = 2 <;> by_cases hl : 0 < l <;> simp [h2, hl]

/-- The product of a word's generators, every partial product materialised. -/
def wordTbl {B : ℕ} (gen : ℤ → Tbl K B) (word : List ℤ) : Tbl K B :=
  word.foldr (fun l acc => mulTbl (gen l) acc) (toTbl 1)

theorem ofTbl_wordTbl {B : ℕ} (gen : ℤ → Tbl K B) (word : List ℤ) :
    ofTbl (wordTbl gen word) = (word.map fun l => ofTbl (gen l)).prod := by
  induction word with
  | nil => simp [wordTbl, ofTbl_toTbl]
  | cons l rest ih => simp only [wordTbl, List.foldr_cons, ofTbl_mulTbl, List.map_cons, List.prod_cons] at ih ⊢; rw [ih]

/-- The closure with every generator built once per total label and every partial product materialised. -/
def closureEval (A : K) (word : List ℤ) (n : ℕ) : K :=
  ((totals n).map fun j =>
    let s2p := sigma2Tbl A n j true
    let s2m := sigma2Tbl A n j false
    let s1p := toTbl (sigma1 A n j true)
    let s1m := toTbl (sigma1 A n j false)
    let gen : ℤ → Tbl K (dim n j) := fun l =>
      if l.natAbs = 2 then (if 0 < l then s2p else s2m) else (if 0 < l then s1p else s1m)
    loop A j * trace (ofTbl (wordTbl gen word))).sum

theorem closureEval_eq (A : K) (word : List ℤ) (n : ℕ) : closureEval A word n = closure A word n := by
  unfold closureEval closure
  congr 1
  apply List.map_congr_left
  intro j _
  have hg : ∀ l : ℤ, ofTbl (if l.natAbs = 2 then (if 0 < l then sigma2Tbl A n j true else sigma2Tbl A n j false)
      else (if 0 < l then toTbl (sigma1 A n j true) else toTbl (sigma1 A n j false))) = rho A n j l := by
    intro l
    by_cases h2 : l.natAbs = 2 <;> by_cases hl : 0 < l <;> simp [h2, hl, rho, sigma2Tbl_eq, ofTbl_toTbl]
  simp only [ofTbl_wordTbl, hg]

/-- `J(N)/[N]` through the materialised closure. -/
def jonesEval (A : K) (word : List ℤ) (n : ℕ) : K :=
  let w := writhe word
  let J := closureEval A word n * A ^ (-(w * n * (n + 2)))
  let J := if ((n : ℤ) * (w + 1)) % 2 = 0 then J else -J
  J / qint A (n + 1)

theorem jonesEval_eq (A : K) (word : List ℤ) (n : ℕ) : jonesEval A word n = jones A word n := by
  simp only [jonesEval, jones, closureEval_eq]

end Eval

end JonesRec.Engine

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.Engine.sixjRec_eq
#print axioms JonesRec.Engine.ofTbl_toTbl
#print axioms JonesRec.Engine.sixjRecTbl_eq
#print axioms JonesRec.Engine.ofTbl_wordTbl
#print axioms JonesRec.Engine.sigma2Tbl_eq
#print axioms JonesRec.Engine.closureEval_eq
#print axioms JonesRec.Engine.jonesEval_eq
