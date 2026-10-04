import JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811

namespace JonesRec.Skein.K811Color2FirstAxisBoundary811
open K811Color2FirstAxisMovingPole811
open QSeries.RacahNewton (power_minus_ne power_difference_ne)
noncomputable section
variable {K : Type*} [Field K]

/-- The upper flux zero occurs at a regular rational flux point, including the
actual old second-axis endpoint. No 0/0 specialization is used. -/
theorem actual_upper_denominator_ne (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) :
    ((v^k2)^2-v^4*(v^n)^2)*(1-v^4*(v^n)^2*(v^(n+1))^2)≠0 := by
  have hy : (v^k2)^2-v^4*(v^n)^2≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have hh : v^4*(v^n)^2*(v^(n+1))^2-1≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  exact mul_ne_zero hy (sub_ne_zero.mpr (sub_ne_zero.mp hh).symm)

/-- The lower flux coefficient really is nonzero throughout the original
finite second box; its state-weighted contribution must be retained. -/
theorem actual_lower_flux_ne (v : K) [Ore.QGeneric v] (n k2 : ℕ)
    (h2 : k2≤n) : flux v (v^n) 1 ((v^k2)^2)≠0 := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hy : (v^k2)^2-v^4*(v^n)^2≠0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have hh2 : v^2*(v^n)^2-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hh4 : v^4*(v^n)^2-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hh8 : v^8*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have h2r := sub_ne_zero.mpr (sub_ne_zero.mp hh2).symm
  have h4r := sub_ne_zero.mpr (sub_ne_zero.mp hh4).symm
  have h8r := sub_ne_zero.mpr (sub_ne_zero.mp hh8).symm
  unfold flux
  simp only [mul_one]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv)
      (pow_ne_zero _ (pow_ne_zero _ hv))) h2r) h8r)
    (mul_ne_zero hy h4r)

#print axioms actual_upper_denominator_ne
#print axioms actual_lower_flux_ne
end
end JonesRec.Skein.K811Color2FirstAxisBoundary811
