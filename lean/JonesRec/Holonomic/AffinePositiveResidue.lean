import JonesRec.Holonomic.AffineResidue

/-! Boundary elimination with a positive residue modulus even when the
eliminated affine slope is negative. This preserves the natural external
index in the recurrence induction. -/
namespace JonesRec.Holonomic.AffineIndex
variable {r : ℕ}

def boundaryQuotientModulus (a : AffineIndex r) (s d t : ℤ)
    (ρ : Index r) : AffineIndex r where
  constant := (t-a.eval ρ)/s
  coeff i := -(d/s)*a.coeff i

theorem boundary_dvd_modulus_residue (a : AffineIndex r) (s d t : ℤ)
    (ρ n : Index r) (hd : s ∣ d) :
    s ∣ t-a.eval (residuePoint d ρ n) ↔ s ∣ t-a.eval ρ := by
  rw [eval_residuePoint]
  have hh : s ∣ d*a.linear n := dvd_mul_of_dvd_left hd _
  constructor
  · intro h
    have h' := dvd_add h hh
    convert h' using 1 <;> first | rfl | ring
  · intro h
    have h' := dvd_sub h hh
    convert h' using 1 <;> first | rfl | ring

theorem boundaryQuotientModulus_eval (a : AffineIndex r) (s d t : ℤ)
    (ρ n : Index r) (hs : s ≠ 0) (hds : s ∣ d) (hd : s ∣ t-a.eval ρ) :
    (a.boundaryQuotientModulus s d t ρ).eval n =
      (t-a.eval (residuePoint d ρ n))/s := by
  have hd' := (boundary_dvd_modulus_residue a s d t ρ n hds).mpr hd
  have he : (a.boundaryQuotientModulus s d t ρ).eval n =
      (t-a.eval ρ)/s - (d/s)*a.linear n := by
    simp [boundaryQuotientModulus, eval, linear, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, sub_eq_add_neg, mul_assoc]
  apply mul_left_cancel₀ hs
  rw [Int.mul_ediv_cancel' hd', he, mul_sub, Int.mul_ediv_cancel' hd,
    ← mul_assoc, Int.mul_ediv_cancel' hds, eval_residuePoint]
  ring

/-- The canonical modulus is positive for either sign of the slope. -/
theorem boundaryQuotient_natAbs_eval (a : AffineIndex r) (s t : ℤ)
    (ρ n : Index r) (hs : s ≠ 0) (hd : s ∣ t-a.eval ρ) :
    (a.boundaryQuotientModulus s (s.natAbs : ℤ) t ρ).eval n =
      (t-a.eval (residuePoint (s.natAbs : ℤ) ρ n))/s := by
  exact boundaryQuotientModulus_eval a s _ t ρ n hs
    (Int.dvd_natAbs.mpr (dvd_refl s)) hd

end JonesRec.Holonomic.AffineIndex

#print axioms JonesRec.Holonomic.AffineIndex.boundaryQuotient_natAbs_eval
