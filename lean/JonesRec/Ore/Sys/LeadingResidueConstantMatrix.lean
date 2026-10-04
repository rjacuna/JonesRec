import JonesRec.Ore.Sys.LeadingResiduePhi0
set_option autoImplicit false
namespace JonesRec.Ore.DCurv.LeadingResidue
open Polynomial JonesRec.Ore.Native
variable {k : Type*} [Field k]

theorem capped_replace_below {p f l z : k[X]} {cap b : ℕ}
    (h : Capped p cap b f l) (he : b < cap → l = z) : Capped p cap b f z := by
  unfold Capped at *
  split at h
  next hb => rw [if_pos hb, ← he hb]; exact h
  next hb => rw [if_neg hb]; exact h

theorem sum_constant_products (n b : ℕ) (v w : Fin n → ℕ) (A B : Fin n → k) :
    (∑ t : Fin n, if b = v t + w t then C (A t) * C (B t) else 0) =
      C (∑ t : Fin n, if b = v t + w t then A t * B t else 0) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp only [C_mul, C_0]

/-- A linear-factor residue stage can be compressed by exact scalar balances.
Only unsaturated entries need a scalar equality; saturation is divisibility.
The finite scalar checks cannot replace the actual source and state premises. -/
theorem capped_phi0_next_constant_entry (p : k[X]) (rb : ℕ → k[X])
    (n : ℕ) (a : k) (m cap : ℕ)
    (LA LB : Matrix (Fin n) (Fin n) k)
    (v w : Fin n → ℕ) (i j : Fin n) (b : ℕ) (z : k)
    (hA : ∀ t, Capped p cap (v t) (Phi0 rb n a m i t) (C (LA i t)))
    (hB : ∀ t, Capped p cap (w t)
      (((C0poly rb n).map (shiftPow a m)) t j) (C (LB t j)))
    (hv : ∀ t, v t ≤ cap) (hw : ∀ t, w t ≤ cap)
    (hb : b ≤ cap) (hcost : ∀ t, b ≤ v t + w t)
    (hbalance : b < cap → (∑ t, if b = v t + w t then LA i t * LB t j else 0) = z) :
    Capped p cap b (Phi0 rb n a (m + 1) i j) (C z) := by
  have h := capped_phi0_next_entry p rb n a m cap
    (fun r t => C (LA r t)) (fun t s => C (LB t s)) v w i j b
    hA hB hv hw hb hcost
  rw [sum_constant_products] at h
  exact capped_replace_below h (fun hlt => congrArg C (hbalance hlt))

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_replace_below
#print axioms JonesRec.Ore.DCurv.LeadingResidue.sum_constant_products
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_phi0_next_constant_entry
