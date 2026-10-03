import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Local-to-global matrix assembly for a bandwidth-one loop. This lemma
isolates elementary linear algebra; the actual loop data must be supplied by
LoopRacah and exact colored twists, not by fitting the desired identity. -/
namespace JonesRec.Skein
open Matrix
variable {K : Type*} [Field K] {d : ℕ}

noncomputable def twistConjugate (t : Fin d → K) (Y : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K := diagonal (fun i => (t i)⁻¹) * Y * diagonal t

theorem twistConjugate_entry (t : Fin d → K) (Y : Matrix (Fin d) (Fin d) K)
    (i j : Fin d) : twistConjugate t Y i j = Y i j * (t j / t i) := by
  simp only [twistConjugate, mul_diagonal, diagonal_mul, div_eq_mul_inv]
  ring

/-- A genuine local half-twist relation follows from independently checked
neighbor spectra, sparse source support, and the source diagonal balance. -/
theorem halfTwist_matrix_of_local (v m : K) (t x : Fin d → K)
    (Y : Matrix (Fin d) (Fin d) K) (ht : ∀ i, t i ≠ 0)
    (hfar : ∀ i j, i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val → Y i j = 0)
    (hdiag : ∀ i, (1 - v⁻¹ * x i + v⁻¹ ^ 2) * Y i i = -2 * v⁻¹ * m ^ 2)
    (hneighbor : ∀ i j, i.val + 1 = j.val ∨ j.val + 1 = i.val →
      (t j / t i) ^ 2 = v⁻¹ * x j * (t j / t i) - v⁻¹ ^ 2) :
    twistConjugate t (twistConjugate t Y) =
      v⁻¹ • (twistConjugate t Y * diagonal x) - (v⁻¹ ^ 2) • Y -
        (2 * v⁻¹ * m ^ 2) • (1 : Matrix (Fin d) (Fin d) K) := by
  ext i j
  simp only [twistConjugate_entry, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_diagonal, one_apply]
  by_cases hij : i = j
  · subst j
    rw [div_self (ht i), if_pos rfl]
    have h := hdiag i
    linear_combination h
  · rw [if_neg hij]
    by_cases hnear : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have h := hneighbor i j hnear
      linear_combination (Y i j) * h
    · have hzero := hfar i j (by
        have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega)
      rw [hzero]
      ring

#print axioms halfTwist_matrix_of_local
end JonesRec.Skein
