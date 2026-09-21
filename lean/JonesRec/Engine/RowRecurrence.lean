/-
# The 6j tables by the three-term row recurrence

`sixj_rows` / `sixj_rows_fast` (skein/modjones.py) build each 6j table `U[c, e] = {n n c; n j e}` from two directly
computed rows and a three-term recurrence in the row label,

    x(e) U[c, e] = a_c U[c+2, e] + b_c U[c, e] + g_c U[c-2, e],      x(e) = A^{2e+2} + A^{-2e-2}:

the coefficients `(a_c, b_c, g_c)` are solved by Cramer's rule from three sample columns of the directly computed
values, the row is propagated, one more column is verified against its direct value, and the direct row is used
instead wherever the sample system is singular or the check fails.

The published fact this rests on is that the Casimir of strands (2, 3) — diagonal on the `e`-basis with eigenvalue
`x(e)` — is tridiagonal in the `c`-basis, i.e. that column-independent `(a_c, b_c, g_c)` exist.  That is ASSUMED, as
the hypothesis `hrec` below.  What is PROVED is that the construction is then exact: wherever the sample system is
nonsingular, Cramer's rule returns the true coefficients (uniqueness), the propagated row equals the direct row at
every column, and hence the whole table equals the directly computed one, whichever branch each row took.  The
verification column can therefore only fail if the assumption or the arithmetic fails; it guards those, not the
algebra.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace JonesRec.RowRecurrence

open Matrix

variable {K : Type*} [Field K] {E : Type*}

/-- The next row from the two before it, as the engine writes it. -/
def nextRow (x r1 r2 : E → K) (ca cb cg : K) : E → K :=
  fun e => (x e * r1 e - cb * r1 e - cg * r2 e) / ca

/-- If the rows satisfy the recurrence with these coefficients and the leading one is nonzero, the propagated row
IS the next row, at every column. -/
theorem nextRow_eq {x r0 r1 r2 : E → K} {ca cb cg : K} (hca : ca ≠ 0)
    (hrec : ∀ e, x e * r1 e = ca * r0 e + cb * r1 e + cg * r2 e) :
    nextRow x r1 r2 ca cb cg = r0 := by
  funext e
  simp only [nextRow]
  rw [hrec e]
  field_simp
  ring

/-- The 3×3 sample system: row `i` is the sample column `cols i`, the unknowns are `(ca, cb, cg)`. -/
def sys (r0 r1 r2 : E → K) (cols : Fin 3 → E) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => ![r0 (cols i), r1 (cols i), r2 (cols i)] j

/-- Its right-hand side, `x(eᵢ) r1(eᵢ)`. -/
def rhs (x r1 : E → K) (cols : Fin 3 → E) : Fin 3 → K :=
  fun i => x (cols i) * r1 (cols i)

/-- By the recurrence, the sample system sends the true coefficients to the right-hand side. -/
theorem sys_mulVec {x r0 r1 r2 : E → K} {ca cb cg : K} (cols : Fin 3 → E)
    (hrec : ∀ e, x e * r1 e = ca * r0 e + cb * r1 e + cg * r2 e) :
    sys r0 r1 r2 cols *ᵥ ![ca, cb, cg] = rhs x r1 cols := by
  funext i
  simp only [sys, rhs, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  rw [hrec (cols i)]
  ring

/-- Cramer's numerators land on `det` times the true coefficients — no nonsingularity needed for this direction. -/
theorem cramer_sys {x r0 r1 r2 : E → K} {ca cb cg : K} (cols : Fin 3 → E)
    (hrec : ∀ e, x e * r1 e = ca * r0 e + cb * r1 e + cg * r2 e) :
    cramer (sys r0 r1 r2 cols) (rhs x r1 cols) = (sys r0 r1 r2 cols).det • ![ca, cb, cg] := by
  rw [← sys_mulVec cols hrec, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- The 3×3 determinant as the code writes it (`det3m`): expansion along the first column. -/
def det3 (M : Matrix (Fin 3) (Fin 3) K) : K :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
    + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

theorem det3_eq (M : Matrix (Fin 3) (Fin 3) K) : det3 M = M.det := by
  rw [Matrix.det_fin_three]; unfold det3; ring

/-- Cramer's rule as the code computes it: `D_j / D`, the determinant with column `j` replaced by the right-hand
side over the determinant of the system. -/
def cramerCoeff (r0 r1 r2 x : E → K) (cols : Fin 3 → E) (j : Fin 3) : K :=
  det3 ((sys r0 r1 r2 cols).updateCol j (rhs x r1 cols)) / det3 (sys r0 r1 r2 cols)

/-- **Uniqueness.**  With a nonsingular sample system, Cramer's rule returns exactly the recurrence's coefficients. -/
theorem cramerCoeff_eq {x r0 r1 r2 : E → K} {ca cb cg : K} (cols : Fin 3 → E)
    (hrec : ∀ e, x e * r1 e = ca * r0 e + cb * r1 e + cg * r2 e)
    (hdet : (sys r0 r1 r2 cols).det ≠ 0) (j : Fin 3) :
    cramerCoeff r0 r1 r2 x cols j = ![ca, cb, cg] j := by
  unfold cramerCoeff
  rw [det3_eq, det3_eq, ← cramer_apply, cramer_sys cols hrec, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The engine's `Da == 0` test is the division-by-zero guard and nothing else: `D_a = D · a`. -/
theorem Da_eq {x r0 r1 r2 : E → K} {ca cb cg : K} (cols : Fin 3 → E)
    (hrec : ∀ e, x e * r1 e = ca * r0 e + cb * r1 e + cg * r2 e) :
    ((sys r0 r1 r2 cols).updateCol 0 (rhs x r1 cols)).det = (sys r0 r1 r2 cols).det * ca := by
  rw [← cramer_apply, cramer_sys cols hrec]
  simp

/-- Scaling every column by `f e` — the `colf` of `sixj_rows_fast`, which runs Cramer on the unscaled tetrahedra
and scales afterwards — leaves the recurrence, hence its coefficients, unchanged. -/
theorem rec_colscale {x r0 r1 r2 : E → K} {ca cb cg : K} (f : E → K)
    (hrec : ∀ e, x e * r1 e = ca * r0 e + cb * r1 e + cg * r2 e) :
    ∀ e, x e * (r1 e * f e) = ca * (r0 e * f e) + cb * (r1 e * f e) + cg * (r2 e * f e) := by
  intro e
  calc x e * (r1 e * f e) = (x e * r1 e) * f e := by ring
    _ = (ca * r0 e + cb * r1 e + cg * r2 e) * f e := by rw [hrec e]
    _ = _ := by ring

section Table

variable [DecidableEq K]

/-- The engine's table construction, rows indexed by `ℕ`: rows 0 and 1 direct; row `a + 2` from rows `a + 1` and
`a` by the recurrence, with coefficients from three sample columns of the DIRECT values, the column `ver` verified
against its direct value, and the direct row wherever the system is singular (`D = 0`), the leading coefficient
vanishes (`D_a = 0`) or the check fails.  This is `sixj_rows_fast`'s control flow, row for row. -/
def rowsRec (direct : ℕ → E → K) (x : E → K) (cols : Fin 3 → E) (ver : E) : ℕ → E → K
  | 0 => direct 0
  | 1 => direct 1
  | a + 2 =>
    if det3 (sys (direct (a + 2)) (direct (a + 1)) (direct a) cols) = 0 ∨
        det3 ((sys (direct (a + 2)) (direct (a + 1)) (direct a) cols).updateCol 0
          (rhs x (direct (a + 1)) cols)) = 0 then direct (a + 2)
    else
      let row := nextRow x (rowsRec direct x cols ver (a + 1)) (rowsRec direct x cols ver a)
        (cramerCoeff (direct (a + 2)) (direct (a + 1)) (direct a) x cols 0)
        (cramerCoeff (direct (a + 2)) (direct (a + 1)) (direct a) x cols 1)
        (cramerCoeff (direct (a + 2)) (direct (a + 1)) (direct a) x cols 2)
      if row ver = direct (a + 2) ver then row else direct (a + 2)

/-- **The construction is exact.**  Under the tridiagonality hypothesis — column-independent coefficients
`(α r, β r, γ r)` with `x e · direct (r+1) e = α r · direct (r+2) e + β r · direct (r+1) e + γ r · direct r e` — the
engine's table equals the direct table: every row, every column, whichever branch each row took. -/
theorem rowsRec_eq (direct : ℕ → E → K) (x : E → K) (cols : Fin 3 → E) (ver : E) (α β γ : ℕ → K)
    (hrec : ∀ r e, x e * direct (r + 1) e = α r * direct (r + 2) e + β r * direct (r + 1) e + γ r * direct r e) :
    ∀ r, rowsRec direct x cols ver r = direct r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [rowsRec]
    | 1 => simp [rowsRec]
    | a + 2 =>
      have h1 : rowsRec direct x cols ver (a + 1) = direct (a + 1) := ih (a + 1) (by omega)
      have h0 : rowsRec direct x cols ver a = direct a := ih a (by omega)
      rw [rowsRec]
      split_ifs with hbad
      · rfl
      · have hdet : (sys (direct (a + 2)) (direct (a + 1)) (direct a) cols).det ≠ 0 :=
          fun h => hbad (Or.inl (by rw [det3_eq]; exact h))
        have hca : α a ≠ 0 := by
          intro h
          exact hbad (Or.inr (by rw [det3_eq, Da_eq cols (hrec a), h, mul_zero]))
        rw [h1, h0, cramerCoeff_eq cols (hrec a) hdet, cramerCoeff_eq cols (hrec a) hdet,
          cramerCoeff_eq cols (hrec a) hdet]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.tail_cons]
        rw [nextRow_eq hca (hrec a)]
        simp

end Table

end JonesRec.RowRecurrence

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.RowRecurrence.nextRow_eq
#print axioms JonesRec.RowRecurrence.cramer_sys
#print axioms JonesRec.RowRecurrence.cramerCoeff_eq
#print axioms JonesRec.RowRecurrence.Da_eq
#print axioms JonesRec.RowRecurrence.rec_colscale
#print axioms JonesRec.RowRecurrence.rowsRec_eq
