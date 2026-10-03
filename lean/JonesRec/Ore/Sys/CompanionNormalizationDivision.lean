import JonesRec.Ore.Sys.CompanionNormalization
import Mathlib.Algebra.Divisibility.Units

namespace JonesRec.Ore.DCurv
open Polynomial
variable {k : Type*} [Field k]

theorem shiftPoly_inverse (S b : k) (hb : b*S = 1) (p : k[X]) :
    shiftPoly S (shiftPoly b p) = p := by
  simp only [shiftPoly, coe_compRingHom_apply, comp_assoc, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul, hb, C_1, one_mul, comp_X]

/-- Divisibility checked with integer-normalized sources transports to the
original companion product. The source scale must be nonzero; no sequence
annihilation or sampled-window assumption is used. -/
theorem Phi0_dvd_of_scaled_substitute
    (rb : ℕ → k[X]) (n w : ℕ) (α a b S β : k)
    (hα : α ≠ 0) (hb : b*S = 1) (H M : k[X])
    (hH : shiftPoly S H = C β * M)
    (hdiv : ∀ i j, H ∣ Phi0 (fun t => C α * shiftPoly b (rb t)) n a w i j) :
    ∀ i j, M ∣ Phi0 rb n a w i j := by
  intro i j
  have mapped_dvd : shiftPoly S H ∣
      shiftPoly S (Phi0 (fun t => C α * shiftPoly b (rb t)) n a w i j) := by
    obtain ⟨q, hq⟩ := hdiv i j
    refine ⟨shiftPoly S q, ?_⟩
    rw [hq, map_mul]
  have hm : M ∣ shiftPoly S H := by
    rw [hH]
    exact dvd_mul_left M (C β)
  have heq : shiftPoly S (Phi0 (fun t => C α * shiftPoly b (rb t)) n a w i j) =
      C (α^w) * Phi0 rb n a w i j := by
    have hp := congrFun (congrFun (Phi0_scaled_substitute rb n α a b w) i) j
    change Phi0 (fun t => C α * shiftPoly b (rb t)) n a w i j =
      C (α^w) * shiftPoly b (Phi0 rb n a w i j) at hp
    rw [hp, map_mul, shiftPoly_inverse S b hb]
    simp [shiftPoly]
  have h := hm.trans mapped_dvd
  rw [heq] at h
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero w hα))).dvd_mul_left.mp h
end JonesRec.Ore.DCurv
#print axioms JonesRec.Ore.DCurv.shiftPoly_inverse
#print axioms JonesRec.Ore.DCurv.Phi0_dvd_of_scaled_substitute

namespace JonesRec.Ore.DCurv
open Polynomial
variable {k : Type*} [Field k]

theorem C0poly_congr_source {rb sb : ℕ → k[X]} {n : ℕ}
    (h : ∀ i ≤ n, rb i = sb i) : C0poly rb n = C0poly sb n := by
  apply Matrix.ext
  intro i j
  simp only [C0poly, Matrix.of_apply]
  split_ifs <;> simp only [h n le_rfl, h i.val (by omega)]

theorem Phi0_congr_source {rb sb : ℕ → k[X]} {n : ℕ} (a : k)
    (h : ∀ i ≤ n, rb i = sb i) : ∀ w, Phi0 rb n a w = Phi0 sb n a w
  | 0 => rfl
  | w+1 => by rw [Phi0, Phi0, C0poly_congr_source h, Phi0_congr_source a h w]

/-- An exact integral scaling identity suffices for the inverse-substitution
source binding, avoiding rational coefficient normalization during checking. -/
theorem source_of_scaled_forward_identity (p r : k[X]) (S b α : k)
    (hSb : S*b = 1) (h : shiftPoly S p = C α * r) :
    p = C α * shiftPoly b r := by
  have hh := congrArg (shiftPoly b) h
  rw [shiftPoly_inverse b S hSb, map_mul] at hh
  simpa [shiftPoly] using hh
end JonesRec.Ore.DCurv
#print axioms JonesRec.Ore.DCurv.C0poly_congr_source
#print axioms JonesRec.Ore.DCurv.Phi0_congr_source
#print axioms JonesRec.Ore.DCurv.source_of_scaled_forward_identity
