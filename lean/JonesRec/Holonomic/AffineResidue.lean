import JonesRec.Holonomic.ProperTerm

/-! Residue substitution for the affine divisibility guards created when a
numerator-factorial boundary eliminates a non-unit-slope coordinate. -/
namespace JonesRec.Holonomic.AffineIndex
variable {r : ℕ}

def residuePoint (s : ℤ) (ρ n : Index r) : Index r := fun i => ρ i + s*n i

theorem eval_residuePoint (a : AffineIndex r) (s : ℤ) (ρ n : Index r) :
    a.eval (residuePoint s ρ n) = a.eval ρ + s*a.linear n := by
  simp only [eval, linear, residuePoint, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm]
  ring

/-- On each residue class the divisibility guard is independent of the new
lattice coordinates. The residue representatives need not be canonical. -/
theorem boundary_dvd_residue (a : AffineIndex r) (s t : ℤ) (ρ n : Index r) :
    s ∣ t-a.eval (residuePoint s ρ n) ↔ s ∣ t-a.eval ρ := by
  rw [eval_residuePoint]
  constructor
  · intro h
    have h' := dvd_add h (dvd_mul_right s (a.linear n))
    convert h' using 1 <;> first | rfl | ring
  · intro h
    have h' := dvd_sub h (dvd_mul_right s (a.linear n))
    convert h' using 1 <;> first | rfl | ring

def boundaryQuotient (a : AffineIndex r) (s t : ℤ) (ρ : Index r) : AffineIndex r where
  constant := (t-a.eval ρ)/s
  coeff i := -a.coeff i

/-- Once the residue guard holds, the eliminated coordinate is again an
integer-affine expression, with no rounded division depending on n. -/
theorem boundaryQuotient_eval (a : AffineIndex r) (s t : ℤ) (ρ n : Index r)
    (hs : s ≠ 0) (hd : s ∣ t-a.eval ρ) :
    (a.boundaryQuotient s t ρ).eval n = (t-a.eval (residuePoint s ρ n))/s := by
  have hd' := (boundary_dvd_residue a s t ρ n).mpr hd
  have he : (a.boundaryQuotient s t ρ).eval n =
      (t-a.eval ρ)/s - a.linear n := by
    simp [boundaryQuotient, eval, linear, Finset.sum_neg_distrib, sub_eq_add_neg]
  apply mul_left_cancel₀ hs
  rw [Int.mul_ediv_cancel' hd']
  rw [he, mul_sub, Int.mul_ediv_cancel' hd, eval_residuePoint]
  ring

end JonesRec.Holonomic.AffineIndex

#print axioms JonesRec.Holonomic.AffineIndex.boundaryQuotient_eval
