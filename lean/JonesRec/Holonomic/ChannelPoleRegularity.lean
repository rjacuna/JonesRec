import JonesRec.Ore.Germ

/-! Support-domain pole exclusions and upper-face flux normalizations.
These lemmas say nothing about lower or creation faces, or annihilation. -/
namespace JonesRec.Holonomic.ChannelPoleRegularity
variable {K : Type*} [Field K]

/-- The upper support evaluation point. -/
def upperPoint (v : K) (n : ℕ) : K := v^2 * (v^n)^2

theorem point_at_upper (v : K) (n : ℕ) : v^(2*(n+1)) = upperPoint v n := by
  unfold upperPoint
  rw [show 2*(n+1)=2+n*2 by omega, pow_add, pow_mul]

/-- Negative poles lie outside every nonnegative lattice point. -/
theorem ne_negative_pole (v : K) [Ore.QGeneric v] (n k j : ℕ) (hj : 1 ≤ j) :
    v^(2*k) ≠ 1 / (v^(2*j)*(v^n)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v^(2*j)*(v^n)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv)
    (pow_ne_zero _ (pow_ne_zero _ hv))
  intro h
  have he := (eq_div_iff hd).mp h
  apply Ore.QGeneric.pow_ne_one (q := v) (2*k+(2*j+n*2)) (by omega)
  calc
    v^(2*k+(2*j+n*2)) = v^(2*k)*(v^(2*j)*(v^n)^2) := by
      simp only [pow_add, pow_mul]
    _ = 1 := he

/-- Positive poles with j≥2 lie beyond the upper support point. -/
theorem ne_positive_pole (v : K) [Ore.QGeneric v] (n k j : ℕ)
    (hk : k ≤ n+1) (hj : 2 ≤ j) : v^(2*k) ≠ v^(2*j)*(v^n)^2 := by
  intro h
  have he : v^(2*k) = v^(2*j+n*2) := by simpa only [pow_add, pow_mul] using h
  have hi := Ore.qpow_injective v he
  omega

theorem negative_denominator_ne (v : K) [Ore.QGeneric v] (n k j : ℕ) (hj : 1 ≤ j) :
    v^(2*k) - 1 / (v^(2*j)*(v^n)^2) ≠ 0 :=
  sub_ne_zero.mpr (ne_negative_pole v n k j hj)

theorem positive_denominator_ne (v : K) [Ore.QGeneric v] (n k j : ℕ)
    (hk : k ≤ n+1) (hj : 2 ≤ j) : v^(2*k) - v^(2*j)*(v^n)^2 ≠ 0 :=
  sub_ne_zero.mpr (ne_positive_pole v n k j hk hj)

theorem upperPoint_ne_zero (v : K) [Ore.QGeneric v] (n : ℕ) : upperPoint v n ≠ 0 := by
  rw [← point_at_upper]
  exact pow_ne_zero _ Ore.QGeneric.ne_zero

theorem upper_negative_denominator_ne (v : K) [Ore.QGeneric v] (n j : ℕ) (hj : 1 ≤ j) :
    upperPoint v n - 1 / (v^(2*j)*(v^n)^2) ≠ 0 := by
  rw [← point_at_upper]
  exact negative_denominator_ne v n (n+1) j hj

theorem upper_positive_denominator_ne (v : K) [Ore.QGeneric v] (n j : ℕ) (hj : 2 ≤ j) :
    upperPoint v n - v^(2*j)*(v^n)^2 ≠ 0 := by
  rw [← point_at_upper]
  exact positive_denominator_ne v n (n+1) j le_rfl hj

/-- The excluded j=1 positive pole is exactly the upper support point. -/
theorem positive_one_upper_singular (v : K) (n : ℕ) :
    v^(2*(n+1)) - v^(2*1)*(v^n)^2 = 0 := by
  rw [point_at_upper]
  simp [upperPoint]

/-- The algebraic vanishing identity needs no division cancellation. -/
theorem normalized_pole_at_upper (v beta : K) (n : ℕ) :
    1 / (v^(2*(n+1))-beta) - 1 / (upperPoint v n-beta) = 0 := by
  rw [point_at_upper, sub_self]

theorem normalized_zero_orbit_at_upper (v : K) (n : ℕ) :
    1 / v^(2*(n+1)) - 1 / upperPoint v n = 0 := by
  rw [point_at_upper, sub_self]

theorem normalized_linear_at_upper (v : K) (n : ℕ) :
    v^(2*(n+1)) - upperPoint v n = 0 := by
  rw [point_at_upper, sub_self]

end JonesRec.Holonomic.ChannelPoleRegularity
