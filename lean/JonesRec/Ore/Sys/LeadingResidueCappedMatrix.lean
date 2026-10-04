import JonesRec.Ore.Sys.LeadingResidueCapped
import Mathlib.Data.Matrix.Mul

namespace JonesRec.Ore.DCurv.LeadingResidue
variable {R : Type*} [CommRing R]
variable {m n k : Type*} [Fintype n]

theorem capped_replace {p f l z : R} {cap b : ℕ}
    (h : Capped p cap b f l) (hz : p ∣ l - z) : Capped p cap b f z := by
  unfold Capped at *
  split at h
  next hb => rw [if_pos hb]; exact replace h hz
  next hb => rw [if_neg hb]; exact h

theorem capped_matrix_mul_entry (p : R) (cap : ℕ)
    (A LA : Matrix m n R) (B LB : Matrix n k R)
    (v w : n → ℕ) (i : m) (j : k) (b : ℕ)
    (hA : ∀ t, Capped p cap (v t) (A i t) (LA i t))
    (hB : ∀ t, Capped p cap (w t) (B t j) (LB t j))
    (hv : ∀ t, v t ≤ cap) (hw : ∀ t, w t ≤ cap)
    (hb : b ≤ cap) (hcost : ∀ t, b ≤ v t + w t) :
    Capped p cap b ((A * B) i j)
      (∑ t, if b = v t + w t then LA i t * LB t j else 0) := by
  classical
  rw [Matrix.mul_apply]
  exact capped_sum Finset.univ (fun t _ =>
    capped_mul_lowered (hA t) (hB t) (hv t) (hw t) hb (hcost t))

theorem capped_matrix_mul_entry_final (p : R) (cap : ℕ)
    (A LA : Matrix m n R) (B LB : Matrix n k R)
    (v w : n → ℕ) (i : m) (j : k) (b : ℕ)
    (hA : ∀ t, Capped p cap (v t) (A i t) (LA i t))
    (hB : ∀ t, Capped p cap (w t) (B t j) (LB t j))
    (hv : ∀ t, v t ≤ cap) (hw : ∀ t, w t ≤ cap)
    (hb : b ≤ cap) (hcost : ∀ t, b ≤ v t + w t)
    (hnext : cap ≤ b + 1)
    (hl : p ∣ ∑ t, if b = v t + w t then LA i t * LB t j else 0) :
    p ^ cap ∣ (A * B) i j :=
  capped_final (capped_matrix_mul_entry p cap A LA B LB v w i j b
    hA hB hv hw hb hcost) hnext hl

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_replace
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_matrix_mul_entry
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_matrix_mul_entry_final
