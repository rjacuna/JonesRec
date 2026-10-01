import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Polynomial determinant support bounds for quantitative elimination.
Use q as the polynomial variable and a commutative ring containing Q as
coefficient ring. Column-dependent widths avoid charging every column the maximum.
These bounds do not assert existence or nonvanishing of any minor. -/
namespace JonesRec.Ore
open Polynomial Matrix

theorem determinant_natDegree_le_columns {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (w : ι → ℕ)
    (hw : ∀ i j, (M i j).natDegree ≤ w j) :
    M.det.natDegree ≤ ∑ j, w j := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ ≤ (∏ i, M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · simp [h, Units.neg_smul]
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i, w i := Finset.sum_le_sum (fun i _ => hw (σ i) i)

theorem determinant_natDegree_le {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (w : ℕ)
    (hw : ∀ i j, (M i j).natDegree ≤ w) :
    M.det.natDegree ≤ Fintype.card ι * w := by
  simpa using determinant_natDegree_le_columns M (fun _ => w) hw

/-- Any selected square minor obeys the same support budget; selection need
not be injective (repeated rows or columns merely give a zero determinant). -/
theorem minor_natDegree_le {R α β : Type*} [CommRing R]
    (M : Matrix α β R[X]) (r : ℕ) (rows : Fin r → α) (cols : Fin r → β)
    (w : β → ℕ) (hw : ∀ i j, (M i j).natDegree ≤ w j) :
    (M.submatrix rows cols).det.natDegree ≤ ∑ j, w (cols j) :=
  determinant_natDegree_le_columns _ _ (fun i j => hw (rows i) (cols j))

/-- Column monomial translations factor out exactly. This is the algebraic
step used after clearing negative q exponents or centering column supports. -/
theorem determinant_monomial_columns {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (lo : ι → ℕ) :
    (Matrix.of fun i j => (X : R[X]) ^ lo j * M i j).det =
      X ^ (∑ j, lo j) * M.det := by
  rw [Matrix.det_mul_row]
  simp only [← Finset.prod_pow_eq_pow_sum]

/-- The determinant support lies in the sum of the column support intervals.
The matrix is supplied in normalized form `X^(lo j) * M i j`, so cancellation
cannot invalidate either endpoint of this inclusion. No domain assumption is
needed, and the theorem includes zero determinants and empty matrices. -/
theorem determinant_coeff_eq_zero_outside {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (lo w : ι → ℕ)
    (hw : ∀ i j, (M i j).natDegree ≤ w j) (k : ℕ)
    (hk : k < ∑ j, lo j ∨ (∑ j, lo j) + (∑ j, w j) < k) :
    ((Matrix.of fun i j => (X : R[X]) ^ lo j * M i j).det).coeff k = 0 := by
  rw [determinant_monomial_columns, Polynomial.coeff_X_pow_mul']
  split_ifs with h
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hd := determinant_natDegree_le_columns M w hw
    omega
  · rfl

/-- Support budgets may be chosen independently for the selected columns of
a minor, as in the minors used in a Cramer kernel construction. -/
theorem minor_coeff_eq_zero_outside {R α β : Type*} [CommRing R]
    (M : Matrix α β R[X]) (r : ℕ) (rows : Fin r → α) (cols : Fin r → β)
    (lo w : β → ℕ) (hw : ∀ i j, (M i j).natDegree ≤ w j) (k : ℕ)
    (hk : k < ∑ j, lo (cols j) ∨
      (∑ j, lo (cols j)) + (∑ j, w (cols j)) < k) :
    ((Matrix.of fun i j => (X : R[X]) ^ lo (cols j) *
      M (rows i) (cols j)).det).coeff k = 0 :=
  determinant_coeff_eq_zero_outside (M.submatrix rows cols)
    (lo ∘ cols) (w ∘ cols) (fun i j => hw (rows i) (cols j)) k hk

end JonesRec.Ore
