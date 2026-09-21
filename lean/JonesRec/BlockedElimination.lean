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
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.Ring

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


section Lift

/-- **Lifting a rank-one selector to the panel's.**  The elementary lemmas above are stated with the selector that
picks out one pivot row; the panel's selector `E` has one row per pivot.  If row `j` of `E` is that pivot row's
indicator, a transformation of the elementary shape is of the panel's shape too — with the same `U` placed in
column `j`.  This is the link between `scale_row_form` / `add_multiple_form` and `ofForm_prod`. -/
theorem ofForm_lift {E : Matrix k m R} {T : Matrix m m R} {i : m} {j : k}
    (hE : E j = Pi.single i 1) (h : OfForm (Matrix.single j i (1 : R)) T) : OfForm E T := by
  obtain ⟨U, rfl⟩ := h
  refine ⟨Matrix.of fun a b => if b = j then U a j else 0, ?_⟩
  congr 1
  ext a c
  rcases eq_or_ne c i with rfl | hc
  · simp [Matrix.mul_apply, Matrix.single_apply, Pi.single_apply, hE]
  · simp [Matrix.mul_apply, Matrix.single_apply, Pi.single_apply, hE, hc, hc.symm]

end Lift

section Deferred

/-! ### The code's bookkeeping

`rref_mod` never touches the trailing block during a panel.  It keeps, alongside the panel, a record `Z` whose
meaning is

    true trailing block  =  stored trailing block  +  Z * S,

where `S` holds the trailing parts of the panel's pivot rows as stored — which is their value throughout the panel,
since nothing deferred touches a pivot row's trailing part.  Each elementary operation updates `Z` alone, by the
rules below, which are the code's rules line for line (`Z[r] *= s; Z[r, kk] += s - 1` for a scaling,
`Z[i] -= m * Z[r]; Z[i, kk] -= m` for an elimination, and a simultaneous row swap of the stored block and `Z`), and
each preserves the meaning; the panel ends with `A += Z * S`, which is the meaning read off.  `meaning_iff_form`
says this is the same fact as `blocked_update`, seen from the data structure rather than from the algebra. -/

variable {n : Type*}

/-- The meaning of the record: the true block `T` is the stored block `A` plus `Z * S`. -/
def Meaning (A T : Matrix m n R) (Z : Matrix m k R) (S : Matrix k n R) : Prop := T = A + Z * S

/-- The meaning is the closed form of the header, when the stored block is the original one and `S` is its pivot
rows: `T = (1 + Z E) A₀`. -/
theorem meaning_iff_form (A₀ T : Matrix m n R) (Z : Matrix m k R) (E : Matrix k m R) :
    Meaning A₀ T Z (E * A₀) ↔ T = (1 + Z * E) * A₀ := by
  rw [Meaning, blocked_update]

/-- **Scaling a pivot row.**  Row `r` is the `kk`-th pivot, so `S kk` is its stored trailing part.  Scaling the true
row by `s` is matched by `Z[r] *= s; Z[r, kk] += s - 1`. -/
theorem meaning_scale {A T : Matrix m n R} {Z : Matrix m k R} {S : Matrix k n R} (h : Meaning A T Z S)
    (r : m) (kk : k) (hS : S kk = A r) (s : R) :
    Meaning A (T.updateRow r (s • T r)) (Z.updateRow r (s • Z r + Pi.single kk (s - 1))) S := by
  unfold Meaning at h ⊢
  ext i c
  by_cases hi : i = r
  · subst hi
    simp only [Matrix.updateRow_self, Matrix.add_apply, Matrix.mul_apply, h, Pi.smul_apply, Pi.add_apply,
      Pi.single_apply, smul_eq_mul, add_mul, mul_add, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, hS]
    ring
  · simp [Matrix.updateRow_ne hi, h, Matrix.mul_apply, Matrix.add_apply]

/-- **Eliminating with a pivot row.**  Subtracting `mm` times the true pivot row `r` from the true row `i ≠ r` is
matched by `Z[i] -= mm * Z[r]; Z[i, kk] -= mm`. -/
theorem meaning_add {A T : Matrix m n R} {Z : Matrix m k R} {S : Matrix k n R} (h : Meaning A T Z S)
    (r i : m) (kk : k) (hS : S kk = A r) (mm : R) (hir : i ≠ r) :
    Meaning A (T.updateRow i (T i - mm • T r)) (Z.updateRow i (Z i - mm • Z r - Pi.single kk mm)) S := by
  unfold Meaning at h ⊢
  ext a c
  by_cases ha : a = i
  · subst ha
    simp only [Matrix.updateRow_self, Matrix.add_apply, Matrix.mul_apply, h, Pi.smul_apply, Pi.sub_apply,
      Pi.single_apply, smul_eq_mul, sub_mul, mul_sub, mul_add, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc, hS]
    ring
  · simp [Matrix.updateRow_ne ha, h, Matrix.mul_apply, Matrix.add_apply]

/-- **A row swap is applied to the stored block and to the record together**, and the meaning survives any row
permutation `σ` applied to both — which is why the code does not defer swaps: they act on `A` and `Z` at once,
outside the `1 + U E` shape, and leave `S` alone. -/
theorem meaning_swap {A T : Matrix m n R} {Z : Matrix m k R} {S : Matrix k n R} (h : Meaning A T Z S)
    (σ : Equiv.Perm m) :
    Meaning (A.submatrix σ id) (T.submatrix σ id) (Z.submatrix σ id) S := by
  unfold Meaning at h ⊢
  ext i c
  simp [h, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.add_apply]

/-- **The flush.**  At the end of the panel the code does `A[:, top:] += Z @ S`, and that is the true block. -/
theorem meaning_flush {A T : Matrix m n R} {Z : Matrix m k R} {S : Matrix k n R} (h : Meaning A T Z S) :
    A + Z * S = T := h.symm

end Deferred

end JonesRec.BlockedElimination

-- No `sorry`: these print only Lean's standard axioms.
#print axioms JonesRec.BlockedElimination.blocked_update
#print axioms JonesRec.BlockedElimination.mulOfForm
#print axioms JonesRec.BlockedElimination.ofForm_prod
#print axioms JonesRec.BlockedElimination.prod_blocked_update
#print axioms JonesRec.BlockedElimination.scale_row_form
#print axioms JonesRec.BlockedElimination.add_multiple_form
#print axioms JonesRec.BlockedElimination.ofForm_lift
#print axioms JonesRec.BlockedElimination.meaning_iff_form
#print axioms JonesRec.BlockedElimination.meaning_scale
#print axioms JonesRec.BlockedElimination.meaning_add
#print axioms JonesRec.BlockedElimination.meaning_swap
#print axioms JonesRec.BlockedElimination.meaning_flush
