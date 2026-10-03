import JonesRec.Skein.EvenChannelTwist

/-! Actual adjacent loop spectrum and colored twist ratios. These discharge
the neighbor premises of HalfTwistMatrix from explicit A-powers. -/
namespace JonesRec.Skein
variable {K : Type*} [Field K]

theorem upper_casimir_ratio (A : K) (hA : A ≠ 0) (a : ℕ) :
    -Engine.casimir A (2 * (a + 1)) =
      A ^ (2 : ℤ) * (-A ^ (4 * (a : ℤ) + 4)) +
        (A ^ (2 : ℤ) * (-A ^ (4 * (a : ℤ) + 4)))⁻¹ := by
  have he : ((2 * (2 * (a + 1)) + 2 : ℕ) : ℤ) = 2 + (4 * (a : ℤ) + 4) := by
    push_cast; ring
  unfold Engine.casimir
  rw [he, zpow_neg, zpow_add₀ hA]
  simp only [mul_neg, inv_neg]
  ring

theorem lower_casimir_ratio (A : K) (hA : A ≠ 0) (a : ℕ) :
    -Engine.casimir A (2 * a) =
      A ^ (2 : ℤ) * (-A ^ (4 * (a : ℤ) + 4))⁻¹ +
        (A ^ (2 : ℤ) * (-A ^ (4 * (a : ℤ) + 4))⁻¹)⁻¹ := by
  have he : ((2 * (2 * a) + 2 : ℕ) : ℤ) = 4 * (a : ℤ) + 2 := by
    push_cast; ring
  have hp : A ^ (2 : ℤ) * (A ^ (4 * (a : ℤ) + 4))⁻¹ =
      (A ^ (4 * (a : ℤ) + 2))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hA, ← zpow_neg]
    congr 1 <;> ring
  unfold Engine.casimir
  rw [he, zpow_neg]
  simp only [inv_neg, mul_neg, hp, inv_inv]
  ring

/-- Both neighboring directions satisfy the precise scalar quadratic needed
by the quantum half-twist formula. -/
theorem actual_neighbor_quadratic (A : K) (hA : A ≠ 0) (n : ℕ)
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (hnear : a + 1 = b ∨ b + 1 = a) :
    (Engine.twist A n n (2 * b) true / Engine.twist A n n (2 * a) true) ^ 2 =
      (A ^ (2 : ℤ))⁻¹ * (-Engine.casimir A (2 * b)) *
        (Engine.twist A n n (2 * b) true / Engine.twist A n n (2 * a) true) -
      (A ^ (2 : ℤ))⁻¹ ^ 2 := by
  have ht := twist_even_ne A hA n a ha
  have hv : A ^ (2 : ℤ) ≠ 0 := zpow_ne_zero _ hA
  rcases hnear with h | h
  · subst b
    rw [twist_even_succ A hA n a hb, mul_div_cancel_right₀ _ ht,
      upper_casimir_ratio A hA a]
    exact neighbor_halfTwist_quadratic _ _ hv (neg_ne_zero.mpr (zpow_ne_zero _ hA))
  · subst a
    have h := twist_even_succ A hA n b ha
    have htb := twist_even_ne A hA n b hb
    have hr : Engine.twist A n n (2 * b) true / Engine.twist A n n (2 * (b + 1)) true =
        (-A ^ (4 * (b : ℤ) + 4))⁻¹ := by
      rw [h]
      field_simp
    rw [hr, lower_casimir_ratio A hA b]
    exact neighbor_halfTwist_quadratic _ _ hv
      (inv_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ hA)))

#print axioms actual_neighbor_quadratic
end JonesRec.Skein
