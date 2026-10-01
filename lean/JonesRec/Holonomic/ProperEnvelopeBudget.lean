import JonesRec.Holonomic.ProperEnvelope

/-! Computable common offset intervals for affine factorial atoms on a shift
box. The interval width is linear in the box side lengths. -/
namespace JonesRec.Holonomic.AffineIndex
variable {r : ℕ}

def shiftLower (a : AffineIndex r) (bound : Fin r → ℕ) : ℤ :=
  ∑ i, min (a.coeff i) 0 * (bound i : ℤ)

def shiftUpper (a : AffineIndex r) (bound : Fin r → ℕ) : ℤ :=
  ∑ i, max (a.coeff i) 0 * (bound i : ℤ)

theorem linear_box_bounds (a : AffineIndex r) (bound : Fin r → ℕ)
    (s : Index r) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i : ℤ)) :
    a.shiftLower bound ≤ a.linear s ∧ a.linear s ≤ a.shiftUpper bound := by
  have hi : ∀ i, min (a.coeff i) 0 * (bound i : ℤ) ≤ a.coeff i * s i ∧
      a.coeff i * s i ≤ max (a.coeff i) 0 * (bound i : ℤ) := by
    intro i
    have h := hs i
    by_cases ha : 0 ≤ a.coeff i
    · rw [min_eq_right ha, max_eq_left ha]
      constructor <;> nlinarith
    · have ha' : a.coeff i ≤ 0 := by omega
      rw [min_eq_left ha', max_eq_right ha']
      constructor <;> nlinarith
  exact ⟨Finset.sum_le_sum (fun i _ => (hi i).1),
    Finset.sum_le_sum (fun i _ => (hi i).2)⟩

theorem shift_width (a : AffineIndex r) (bound : Fin r → ℕ) :
    a.shiftUpper bound - a.shiftLower bound =
      ∑ i, |a.coeff i| * (bound i : ℤ) := by
  rw [shiftUpper, shiftLower, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : 0 ≤ a.coeff i
  · rw [min_eq_right ha, max_eq_left ha, abs_of_nonneg ha]
    ring
  · have ha' : a.coeff i ≤ 0 := by omega
    rw [min_eq_left ha', max_eq_right ha', abs_of_nonpos ha']
    ring

/-- A shift changes the argument by an offset in the computed interval.
This feeds the common-envelope construction without enumerating shift tuples. -/
theorem eval_shift_box (a : AffineIndex r) (bound : Fin r → ℕ)
    (n s : Index r) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ (bound i : ℤ)) :
    a.eval n + a.shiftLower bound ≤ a.eval (n+s) ∧
      a.eval (n+s) ≤ a.eval n + a.shiftUpper bound := by
  rw [eval_add]
  have h := a.linear_box_bounds bound s hs
  omega

end JonesRec.Holonomic.AffineIndex

#print axioms JonesRec.Holonomic.AffineIndex.linear_box_bounds
#print axioms JonesRec.Holonomic.AffineIndex.shift_width
