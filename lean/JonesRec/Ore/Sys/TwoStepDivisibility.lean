import JonesRec.Ore.DCurvGlue

/-! A two-step orbit window needs only its shifted leading coefficient and
one balance per row. The other matrix columns contribute no further checks. -/
namespace JonesRec.Ore.DCurv
open Polynomial Matrix

theorem dvd_Phi0_two_of_column_balances
    {k : Type*} [Field k] (rb : ℕ → k[X]) (n : ℕ) (a : k) (D : k[X])
    (hleading : D ∣ shiftPoly a (rb n))
    (hbalance : ∀ i : Fin n, D ∣ ∑ t : Fin n,
      C0poly rb n i t * -(shiftPoly a (rb t.val))) :
    ∀ i j, D ∣ Phi0 rb n a 2 i j := by
  have hphi : Phi0 rb n a 2 =
      C0poly rb n * (C0poly rb n).map (shiftPoly a) := by
    simp [Phi0]
  intro i j
  rw [hphi, Matrix.mul_apply]
  by_cases hj : j.val + 1 < n
  · have hs (t : Fin n) : shiftPoly a (C0poly rb n t j) =
        if t.val = j.val + 1 then shiftPoly a (rb n) else 0 := by
      by_cases ht : t.val = j.val + 1 <;> simp [C0poly, hj, ht]
    simp_rw [Matrix.map_apply, hs]
    apply Finset.dvd_sum
    intro t _
    by_cases ht : t.val = j.val + 1
    · simp only [if_pos ht]
      exact dvd_mul_of_dvd_right hleading _
    · simp [ht]
  · simpa only [Matrix.map_apply, C0poly, Matrix.of_apply, if_neg hj,
      map_neg] using hbalance i

end JonesRec.Ore.DCurv
#print axioms JonesRec.Ore.DCurv.dvd_Phi0_two_of_column_balances
