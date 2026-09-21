/-
# Why blocking Gauss-Jordan elimination is exact

`aj/qhsolve.py`'s `rref_mod` eliminates a *panel* of columns, then brings the whole trailing block up to date with a
single matrix product instead of one rank-one pass per pivot.  The correctness of that deferral is not obvious, and
a version that gets it subtly wrong still returns a matrix in reduced form with the right pivots and only the wrong
values — so it is worth proving rather than testing alone.

The argument has three steps, and each is a theorem below.

1. Gauss-Jordan only ever adds multiples of a **pivot** row to other rows, and scales pivot rows.  Every such
   elementary operation is left multiplication by a matrix of the shape `1 + U * E`, where `E` selects the panel's
   pivot rows and `U` is narrow (one column per pivot).  `scale_row_form` and `add_multiple_form`.

2. Matrices of that shape, for a **fixed** `E`, are closed under multiplication.  So the composite of the whole
   panel is again `1 + U * E` for some accumulated `U` — which is exactly what the implementation accumulates in
   its `Z` array, and which is *not* recoverable from the reduced pivot columns afterwards.  `mulOfForm`.

3. For such a matrix, acting on the trailing block is one product: `(1 + U * E) * X = X + U * (E * X)`.
   `blocked_update`.  Since `E * X` is just the pivot rows of `X`, this is precisely the implementation's
   `A[:, top:] += Z @ A[prows, top:]`.

Step 3 also explains why row swaps are applied immediately rather than deferred: a permutation is not of the form
`1 + U * E` for an `E` that selects only the panel's pivot rows, so it falls outside the closure in step 2.

Everything here is over an arbitrary commutative (semi)ring, so it covers `GF(p)` in particular, and nothing
depends on the field being finite or on the matrices being square.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

namespace JonesRec.BlockedElimination

open Matrix

variable {R : Type*} [CommRing R]
variable {m k n : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- **The deferred update is exact.**  A transformation of the form `1 + U * E` acts on a block `X` by adding
`U * (E * X)`.  `E * X` picks out the pivot rows of `X`, so the whole panel's effect on the trailing block is one
matrix product — which is the optimisation. -/
theorem blocked_update (U : Matrix m k R) (E : Matrix k m R) (X : Matrix m n R) :
    (1 + U * E) * X = X + U * (E * X) := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- **The shape is closed under composition.**  Two panel operations compose to another of the same shape, with an
accumulated `U`.  Iterating this is why the whole panel — however many pivots it has — is still a single
`1 + U * E`, and why `U` must be accumulated as the operations happen. -/
theorem mulOfForm (U₁ U₂ : Matrix m k R) (E : Matrix k m R) :
    (1 + U₁ * E) * (1 + U₂ * E) = 1 + (U₁ + U₂ + U₁ * (E * U₂)) * E := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- The composite of a list of panel operations is of the same shape.  Stated as: the set of matrices of the form
`1 + U * E` (for a fixed `E`) contains `1` and is closed under multiplication, hence contains every finite product.
This is the induction that step 2 of the header needs. -/
def OfForm (E : Matrix k m R) (T : Matrix m m R) : Prop := ∃ U : Matrix m k R, T = 1 + U * E

theorem ofForm_one (E : Matrix k m R) : OfForm E (1 : Matrix m m R) :=
  ⟨0, by simp⟩

theorem ofForm_mul {E : Matrix k m R} {S T : Matrix m m R}
    (hS : OfForm E S) (hT : OfForm E T) : OfForm E (S * T) := by
  obtain ⟨U₁, rfl⟩ := hS
  obtain ⟨U₂, rfl⟩ := hT
  exact ⟨U₁ + U₂ + U₁ * (E * U₂), mulOfForm U₁ U₂ E⟩

theorem ofForm_prod {E : Matrix k m R} :
    ∀ (L : List (Matrix m m R)), (∀ T ∈ L, OfForm E T) → OfForm E L.prod
  | [], _ => by simpa using ofForm_one E
  | T :: L, h => by
      rw [List.prod_cons]
      exact ofForm_mul (h T (by simp)) (ofForm_prod L fun S hS => h S (by simp [hS]))

/-- **A panel's whole transformation acts on the trailing block in one product.**  Combining the two theorems: if
`T` is any composite of panel operations, then applying it to `X` costs one multiplication by the accumulated `U`.
This is the statement the implementation relies on. -/
theorem prod_blocked_update {E : Matrix k m R} {T : Matrix m m R} (hT : OfForm E T) (X : Matrix m n R) :
    ∃ U : Matrix m k R, T * X = X + U * (E * X) := by
  obtain ⟨U, rfl⟩ := hT
  exact ⟨U, blocked_update U E X⟩

section Elementary

/-- **Scaling a pivot row is of the shape.**  Multiplying row `i` by `c` is `1 + (c-1) • single i i`, and
`single i j 1 * single j i 1 = single i i 1`, so it factors through the row selector `E = single j i 1`. -/
theorem scale_row_form (i : m) (j : k) (c : R) :
    OfForm (Matrix.single j i (1 : R)) (1 + Matrix.single i i (c - 1)) := by
  refine ⟨Matrix.single i j (c - 1), ?_⟩
  rw [Matrix.single_mul_single_same, mul_one]

/-- **Adding a multiple of a pivot row to another row is of the shape**, with the SAME selector.  Since both
elementary operations share `E`, the closure theorem applies to their composite, which is the panel. -/
theorem add_multiple_form (i l : m) (j : k) (c : R) :
    OfForm (Matrix.single j i (1 : R)) (1 + Matrix.single l i c) := by
  refine ⟨Matrix.single l j c, ?_⟩
  rw [Matrix.single_mul_single_same, mul_one]

end Elementary

end JonesRec.BlockedElimination

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.BlockedElimination.blocked_update
#print axioms JonesRec.BlockedElimination.mulOfForm
#print axioms JonesRec.BlockedElimination.ofForm_prod
#print axioms JonesRec.BlockedElimination.prod_blocked_update
#print axioms JonesRec.BlockedElimination.scale_row_form
#print axioms JonesRec.BlockedElimination.add_multiple_form
