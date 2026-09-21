/-
# The trace of a braid word without the last product

`BraidRep.trace_word` (skein/modjones.py) evaluates `tr ρ(word)` for a 3-braid word by folding every factor but the
last into a running product and reading the trace off the last factor: `tr(R M) = Σ_ab R_ab M_ba`.  Diagonal
generators (σ₁, σ₃) are never materialised as matrices — a pending diagonal scales rows or columns instead — and a
run of equal letters is one power.  The test suite checks this against the plain product at points of a finite
field for a dozen words; here it is proved for every word, every basis size and every commutative ring.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace JonesRec.TraceWord

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- A factor of the representation: a diagonal generator carried as its vector (the engine's `('d', v)`), or a
dense one (`('m', M)`). -/
inductive Factor (n R : Type*)
  | diag (d : n → R)
  | mat (M : Matrix n n R)

namespace Factor

/-- The matrix a factor stands for. -/
def toMat : Factor n R → Matrix n n R
  | diag d => diagonal d
  | mat M => M

/-- The engine's running product `R · F`: diagonal times diagonal is elementwise, a pending diagonal scales the
rows of a matrix, a matrix times a diagonal scales its columns, and only matrix times matrix is a product. -/
def step : Factor n R → Factor n R → Factor n R
  | diag v, diag w => diag fun i => v i * w i
  | diag v, mat M => mat (Matrix.of fun i j => v i * M i j)
  | mat M, diag w => mat (Matrix.of fun i j => M i j * w j)
  | mat M, mat N => mat (M * N)

theorem toMat_step (F G : Factor n R) : (step F G).toMat = F.toMat * G.toMat := by
  cases F with
  | diag v =>
    cases G with
    | diag w => simp [step, toMat]
    | mat M => ext i j; simp [step, toMat, diagonal_mul]
  | mat M =>
    cases G with
    | diag w => ext i j; simp [step, toMat, mul_diagonal]
    | mat N => rfl

/-- The trace of `R · F`, read off without forming the product. -/
def finalTrace : Factor n R → Factor n R → R
  | diag v, diag w => ∑ i, v i * w i
  | diag v, mat M => ∑ i, v i * M i i
  | mat M, diag w => ∑ i, M i i * w i
  | mat M, mat N => ∑ i, ∑ j, M i j * N j i

theorem finalTrace_eq (F G : Factor n R) : finalTrace F G = trace (F.toMat * G.toMat) := by
  cases F with
  | diag v =>
    cases G with
    | diag w => simp [finalTrace, toMat, trace]
    | mat M => simp [finalTrace, toMat, trace, diagonal_mul]
  | mat M =>
    cases G with
    | diag w => simp [finalTrace, toMat, trace, mul_diagonal]
    | mat N => simp [finalTrace, toMat, trace, mul_apply]

/-- A run of `r` equal letters as one factor: the elementwise power of a diagonal (`pow_vec(d, r)`), the matrix
power otherwise. -/
def pow : Factor n R → ℕ → Factor n R
  | diag d, r => diag fun i => d i ^ r
  | mat M, r => mat (M ^ r)

theorem toMat_pow (F : Factor n R) (r : ℕ) : (F.pow r).toMat = F.toMat ^ r := by
  cases F with
  | diag d => simp only [pow, toMat, diagonal_pow]; rfl
  | mat M => rfl

end Factor

open Factor

/-- `trace_word`: fold every factor but the last into the running product, then trace against the last one.  An
empty word is the identity, whose trace is the basis size. -/
def traceWord : List (Factor n R) → R
  | [] => (Fintype.card n : R)
  | [F] => trace F.toMat
  | F :: G :: rest => go F (G :: rest)
where
  go (acc : Factor n R) : List (Factor n R) → R
    | [] => trace acc.toMat
    | [G] => finalTrace acc G
    | G :: H :: rest => go (step acc G) (H :: rest)

theorem go_eq (acc : Factor n R) (fs : List (Factor n R)) :
    traceWord.go acc fs = trace (acc.toMat * (fs.map toMat).prod) := by
  induction fs generalizing acc with
  | nil => simp [traceWord.go]
  | cons G rest ih =>
    cases rest with
    | nil => simp [traceWord.go, finalTrace_eq]
    | cons H rest' =>
      simp only [traceWord.go]
      rw [ih, toMat_step]
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]

/-- **The engine's trace is the trace.** -/
theorem traceWord_eq (fs : List (Factor n R)) : traceWord fs = trace (fs.map toMat).prod := by
  match fs with
  | [] => simp [traceWord, trace_one]
  | [F] => simp [traceWord]
  | F :: G :: rest =>
    simp only [traceWord]
    rw [go_eq]
    simp only [List.map_cons, List.prod_cons]

/-- Grouping a word into runs `(factor, length)` changes nothing: the product of `r` copies is the `r`-th power. -/
theorem prod_runs (runs : List (Factor n R × ℕ)) :
    (runs.map fun p => (p.1.pow p.2).toMat).prod
      = (runs.map fun p => List.replicate p.2 p.1.toMat).flatten.prod := by
  induction runs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.prod_cons, List.prod_append, List.prod_replicate]
    rw [ih, toMat_pow]

/-- **The whole of `trace_word`**: runs, powers, pending diagonals and the missing last product together give the
trace of the plain product of the word's letters. -/
theorem traceWord_runs (runs : List (Factor n R × ℕ)) :
    traceWord (runs.map fun p => p.1.pow p.2)
      = trace (runs.map fun p => List.replicate p.2 p.1.toMat).flatten.prod := by
  rw [traceWord_eq, List.map_map, ← prod_runs]
  rfl

end JonesRec.TraceWord

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.TraceWord.Factor.toMat_step
#print axioms JonesRec.TraceWord.Factor.finalTrace_eq
#print axioms JonesRec.TraceWord.traceWord_eq
#print axioms JonesRec.TraceWord.traceWord_runs
