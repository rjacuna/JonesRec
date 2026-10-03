import JonesRec.Skein.EncirclingScalar

/-! Exact neighboring-channel twists for the genuine colored block crossing.
No fitted ratio or finite-color identity is used. -/
namespace JonesRec.Skein
variable {K : Type*} [Field K]

theorem twist_even (A : K) (n a : ℕ) (ha : a ≤ n) :
    Engine.twist A n n (2 * a) true =
      (-1 : K) ^ (n - a) * A ^ (2 * (a : ℤ) * (a + 1) - (n : ℤ) * (n + 2)) := by
  have hs : (n + n - 2 * a) / 2 = n - a := by omega
  have he : (((2 * a) * (2 * a + 2) : ℕ) : ℤ) -
      ((n * (n + 2) : ℕ) : ℤ) - ((n * (n + 2) : ℕ) : ℤ) =
      2 * (2 * (a : ℤ) * (a + 1) - (n : ℤ) * (n + 2)) := by
    push_cast; ring
  unfold Engine.twist
  dsimp only
  rw [hs, he, Int.mul_ediv_cancel_left _ (by norm_num)]
  rfl

theorem twist_even_ne (A : K) (hA : A ≠ 0) (n a : ℕ) (ha : a ≤ n) :
    Engine.twist A n n (2 * a) true ≠ 0 := by
  rw [twist_even A n a ha]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (zpow_ne_zero _ hA)

/-- The next channel's exact twist ratio is uniformly −A^(4a+4). -/
theorem twist_even_succ (A : K) (hA : A ≠ 0) (n a : ℕ) (ha : a + 1 ≤ n) :
    Engine.twist A n n (2 * (a + 1)) true =
      (-A ^ (4 * (a : ℤ) + 4)) * Engine.twist A n n (2 * a) true := by
  rw [twist_even A n (a + 1) ha, twist_even A n a (by omega)]
  have hs : n - a = n - (a + 1) + 1 := by omega
  have he : 2 * ((a + 1 : ℕ) : ℤ) * ((a + 1 : ℕ) + 1) - (n : ℤ) * (n + 2) =
      (4 * (a : ℤ) + 4) + (2 * (a : ℤ) * (a + 1) - (n : ℤ) * (n + 2)) := by
    push_cast; ring
  rw [hs, pow_succ, he, zpow_add₀ hA]
  ring

/-- The scalar identity behind both neighboring-channel half-twist balances. -/
theorem neighbor_halfTwist_quadratic (v r : K) (hv : v ≠ 0) (hr : r ≠ 0) :
    r ^ 2 = v⁻¹ * (v * r + (v * r)⁻¹) * r - v⁻¹ ^ 2 := by
  field_simp
  ring

#print axioms twist_even_succ
#print axioms neighbor_halfTwist_quadratic
end JonesRec.Skein
