import JonesRec.Ore.Sys.LeadingResidueCappedMatrix
import JonesRec.Ore.Native.Phi0Div

set_option autoImplicit false
namespace JonesRec.Ore.DCurv.LeadingResidue
open Polynomial JonesRec.Ore.Native
variable {k : Type*} [Field k]

theorem Phi0_succ_right (rb : ℕ → k[X]) (n : ℕ) (a : k) (m : ℕ) :
    Phi0 rb n a (m + 1) = Phi0 rb n a m * (C0poly rb n).map (shiftPow a m) := by
  have h1 := Phi0_map_prod rb n a (m + 1) (RingHom.id k[X])
  have h0 := Phi0_map_prod rb n a m (RingHom.id k[X])
  simp only [RingHom.id_comp] at h1 h0
  change Phi0 rb n a (m + 1) = _ at h1
  change Phi0 rb n a m = _ at h0
  rw [h1, prod_ofFn_succ_right (fun i => (C0poly rb n).map (shiftPow a i)) m, ← h0]

theorem capped_phi0_next_entry (p : k[X]) (rb : ℕ → k[X]) (n : ℕ) (a : k) (m cap : ℕ)
    (LA LB : Matrix (Fin n) (Fin n) k[X])
    (v w : Fin n → ℕ) (i j : Fin n) (b : ℕ)
    (hA : ∀ t, Capped p cap (v t) (Phi0 rb n a m i t) (LA i t))
    (hB : ∀ t, Capped p cap (w t)
      (((C0poly rb n).map (shiftPow a m)) t j) (LB t j))
    (hv : ∀ t, v t ≤ cap) (hw : ∀ t, w t ≤ cap)
    (hb : b ≤ cap) (hcost : ∀ t, b ≤ v t + w t) :
    Capped p cap b (Phi0 rb n a (m + 1) i j)
      (∑ t, if b = v t + w t then LA i t * LB t j else 0) := by
  rw [Phi0_succ_right]
  exact capped_matrix_mul_entry p cap _ LA _ LB v w i j b hA hB hv hw hb hcost

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.Phi0_succ_right
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_phi0_next_entry
