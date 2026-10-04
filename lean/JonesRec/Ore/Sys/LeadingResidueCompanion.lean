import JonesRec.Ore.Sys.LeadingResiduePhi0
set_option autoImplicit false
namespace JonesRec.Ore.DCurv.LeadingResidue
open Polynomial JonesRec.Ore.Native
variable {k : Type*} [Field k]

theorem capped_neg {p f l : k[X]} {cap v : ℕ}
    (h : Capped p cap v f l) : Capped p cap v (-f) (-l) := by
  unfold Capped at *
  split at h
  next hv => rw [if_pos hv]; exact neg h
  next hv => rw [if_neg hv]; exact dvd_neg.mpr h

/-- Bind every scaled companion entry from source certificates. Zero entries
are saturated divisibility facts and need no residue information. -/
theorem capped_shifted_companion_entry (p : k[X]) (cap n m : ℕ)
    (rb : ℕ → k[X]) (a : k) (v : ℕ → ℕ) (lead : ℕ → k[X])
    (hs : ∀ t ≤ n, Capped p cap (v t) ((shiftPow a m) (rb t)) (lead t))
    (i j : Fin n) :
    Capped p cap
      (if j.val + 1 < n then (if i.val = j.val + 1 then v n else cap) else v i.val)
      (((C0poly rb n).map (shiftPow a m)) i j)
      (if j.val + 1 < n then (if i.val = j.val + 1 then lead n else 0) else -lead i.val) := by
  by_cases hj : j.val + 1 < n
  · by_cases hi : i.val = j.val + 1
    · simpa [C0poly, Matrix.map_apply, hj, hi] using hs n le_rfl
    · simp [C0poly, Matrix.map_apply, hj, hi, Capped]
  · have h := capped_neg (hs i.val (Nat.le_of_lt i.isLt))
    simpa [C0poly, Matrix.map_apply, hj] using h

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_neg
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_shifted_companion_entry
