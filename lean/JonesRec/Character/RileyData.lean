import JonesRec.Character.Riley

/-!
# A checked coefficient-list evaluator for Riley words

Only additions, integer scaling and multiplication by the variable are needed
to multiply by a meridian. The executable evaluator is related to the actual
matrix word over every commutative ring; closed examples can then be checked
by `decide +kernel` without trusting Sage or native evaluation.
-/

namespace JonesRec.Character.Riley

open Polynomial

def evalCoeffs {R : Type*} [CommRing R] (u : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + u * evalCoeffs u cs

def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addCoeffs xs ys

def scaleCoeffs (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c * ·)

theorem evalCoeffs_add {R : Type*} [CommRing R] (u : R) (xs ys : List ℤ) :
    evalCoeffs u (addCoeffs xs ys) = evalCoeffs u xs + evalCoeffs u ys := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs, evalCoeffs]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons y ys => simp only [addCoeffs, evalCoeffs, Int.cast_add, ih]; ring

theorem evalCoeffs_scale {R : Type*} [CommRing R] (u : R) (c : ℤ) (xs : List ℤ) :
    evalCoeffs u (scaleCoeffs c xs) = (c : R) * evalCoeffs u xs := by
  induction xs with
  | nil => simp [scaleCoeffs, evalCoeffs]
  | cons x xs ih =>
    simp only [scaleCoeffs, List.map_cons, evalCoeffs, Int.cast_mul] at *
    rw [ih]; ring

structure MatrixData where
  a : List ℤ
  b : List ℤ
  c : List ℤ
  d : List ℤ
  deriving DecidableEq

def MatrixData.eval {R : Type*} [CommRing R] (D : MatrixData) (u : R) : Mat R :=
  !![evalCoeffs u D.a, evalCoeffs u D.b; evalCoeffs u D.c, evalCoeffs u D.d]

def prependData (a : Bool × ℤ) (D : MatrixData) : MatrixData :=
  if a.1 then
    ⟨addCoeffs D.a (scaleCoeffs a.2 D.c), addCoeffs D.b (scaleCoeffs a.2 D.d), D.c, D.d⟩
  else
    ⟨D.a, D.b, addCoeffs D.c (0 :: scaleCoeffs (-a.2) D.a),
      addCoeffs D.d (0 :: scaleCoeffs (-a.2) D.b)⟩

def wordData : List (Bool × ℤ) → MatrixData
  | [] => ⟨[1], [], [], [1]⟩
  | a :: w => prependData a (wordData w)

theorem prependData_eval {R : Type*} [CommRing R] (u : R)
    (a : Bool × ℤ) (D : MatrixData) :
    (prependData a D).eval u = letter u a * D.eval u := by
  rcases a with ⟨b, e⟩
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [prependData, MatrixData.eval, letter, upper, lower, Matrix.mul_apply,
      Fin.sum_univ_two, evalCoeffs_add, evalCoeffs_scale, evalCoeffs] <;> ring

theorem wordData_eval {R : Type*} [CommRing R] (u : R) (w : List (Bool × ℤ)) :
    (wordData w).eval u = wordMatrix u w := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;>
      simp [wordData, MatrixData.eval, evalCoeffs, wordMatrix]
  | cons a w ih =>
    rw [wordData, prependData_eval, ih]
    rfl

/-- A concrete word computation establishes a polynomial identity in `ℤ[X]`. -/
theorem polynomial_eq_of_data (p q : ℕ) (D : MatrixData)
    (hD : wordData (schubertWord p q) = D) : polynomial p q = evalCoeffs X D.a := by
  have h := congrArg (fun M : Mat ℤ[X] => M 0 0) (wordData_eval (X : ℤ[X]) (schubertWord p q))
  rw [hD] at h
  exact h.symm

/-- The data check includes symmetry; its root equation is the entire relator. -/
theorem relation_iff_of_data {R : Type*} [CommRing R] (p q : ℕ) (u : R) (D : MatrixData)
    (hD : wordData (schubertWord p q) = D)
    (hsym : D.c = 0 :: scaleCoeffs (-1) D.b) :
    wordMatrix u (schubertWord p q) * upper 1 =
      lower u 1 * wordMatrix u (schubertWord p q) ↔ evalCoeffs u D.a = 0 := by
  rw [relation_iff, ← wordData_eval, hD]
  simp only [MatrixData.eval]
  rw [hsym]
  simp [evalCoeffs, evalCoeffs_scale]

end JonesRec.Character.Riley
