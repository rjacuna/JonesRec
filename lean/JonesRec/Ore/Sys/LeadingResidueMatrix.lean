import JonesRec.Ore.Sys.LeadingResidueDivision
import Mathlib.Data.Matrix.Mul

/-! Matrix transport of valuation lower bounds and the leading residue.
Only entries attaining the supplied lower bound contribute to its residue.
All source identities and numerical bound inequalities remain explicit. -/
namespace JonesRec.Ore.DCurv.LeadingResidue

variable {R : Type*} [CommRing R]
variable {m n k : Type*} [Fintype n]

theorem matrix_mul_entry (p : R) (A LA : Matrix m n R) (B LB : Matrix n k R)
    (v w : n → ℕ) (i : m) (j : k) (b : ℕ)
    (hA : ∀ t, Holds p (v t) (A i t) (LA i t))
    (hB : ∀ t, Holds p (w t) (B t j) (LB t j))
    (hb : ∀ t, b ≤ v t + w t) :
    Holds p b ((A * B) i j)
      (∑ t, if b = v t + w t then LA i t * LB t j else 0) := by
  classical
  rw [Matrix.mul_apply]
  exact sum_lowered Finset.univ
    (fun t _ => mul (hA t) (hB t)) (fun t _ => hb t)

theorem matrix_mul_entry_promote (p : R)
    (A LA : Matrix m n R) (B LB : Matrix n k R)
    (v w : n → ℕ) (i : m) (j : k) (b : ℕ)
    (hA : ∀ t, Holds p (v t) (A i t) (LA i t))
    (hB : ∀ t, Holds p (w t) (B t j) (LB t j))
    (hb : ∀ t, b ≤ v t + w t)
    (hl : p ∣ ∑ t, if b = v t + w t then LA i t * LB t j else 0) :
    p ^ (b + 1) ∣ (A * B) i j :=
  promote (matrix_mul_entry p A LA B LB v w i j b hA hB hb) hl

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.matrix_mul_entry
#print axioms JonesRec.Ore.DCurv.LeadingResidue.matrix_mul_entry_promote
