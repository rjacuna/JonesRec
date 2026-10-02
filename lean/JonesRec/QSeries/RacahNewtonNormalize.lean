import JonesRec.QSeries.RacahNewtonSum
import JonesRec.QSeries.Racah
/-! Algebraic normalization from the engine Racah recurrence to the
Newton recurrence. The coefficients use q=v^-2 and C=H^-2. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

noncomputable def risePoly (v H L : K) : K :=
  -(L^2-H^2)*(v^2*H^2-1)*(v^4*H^2*L^2-1)/
    (L^2*v^2*(v^2*H^4-1)*(v^2*H^2+1))
noncomputable def fallPoly (v H L : K) : K :=
  -(H^2-1)*(v^2*L^2-H^2)*(v^2*H^2*L^2-1)/
    (L^2*v^2*(H^2+1)*(v^2*H^4-1))
noncomputable def middlePoly (v H L : K) : K :=
  2*H^2*(v^2*L^2+1)^2/(L^2*v^2*(H^2+1)*(v^2*H^2+1))

theorem rise_to_poly (v H L : K) (hv : v ≠ 0) (hH : H ≠ 0) (hL : L ≠ 0)
    (h1 : v^2*H^4-1 ≠ 0) (h2 : v^2*H^2+1 ≠ 0) :
    rise (v⁻¹^2) (H⁻¹^2) (L⁻¹^2) = risePoly v H L := by
  unfold rise risePoly
  field_simp
  ring

theorem fall_to_poly (v H L : K) (hv : v ≠ 0) (hH : H ≠ 0) (hL : L ≠ 0)
    (h1 : v^2*H^4-1 ≠ 0) (h2 : H^2+1 ≠ 0) :
    fall (v⁻¹^2) (H⁻¹^2) (L⁻¹^2) = fallPoly v H L := by
  unfold fall fallPoly
  field_simp
  ring

/-- The forward engine coefficient after the factorial-prefactor change. -/
theorem normalize_rise (v H L : K) (hv : v ≠ 0) (hH : H ≠ 0) (hL : L ≠ 0)
    (hd : v^2-1 ≠ 0) (h1 : v^2*H^4-1 ≠ 0) (h2 : v^2*H^2+1 ≠ 0)
    (h3 : v^4*H^4-1 ≠ 0) (h4 : v^2*H^2-1 ≠ 0) :
    v * rise (v⁻¹^2) (H⁻¹^2) (L⁻¹^2) =
      racAl v L L H * (-Q v (L/H)*Q v (v^2*L*H)/(Q v (v*H))^2) := by
  rw [rise_to_poly v H L hv hH hL h1 h2]
  unfold risePoly racAl Q
  field_simp
  ring

/-- The backward engine coefficient after the factorial-prefactor change. -/
theorem normalize_fall (v H L : K) (hv : v ≠ 0) (hH : H ≠ 0) (hL : L ≠ 0)
    (hd : v^2-1 ≠ 0) (h1 : v^2*H^4-1 ≠ 0) (h2 : H^2+1 ≠ 0)
    (h3 : H^4-1 ≠ 0) (h4 : v^2*L^2-H^2 ≠ 0) (h5 : v^2*L^2*H^2-1 ≠ 0) :
    v * fall (v⁻¹^2) (H⁻¹^2) (L⁻¹^2) =
      racGa v L L H * (-(Q v H)^2/(Q v (v*L/H)*Q v (v*L*H))) := by
  rw [fall_to_poly v H L hv hH hL h1 h2]
  unfold fallPoly racGa Q
  field_simp
  ring

/-- The diagonal engine coefficient has exactly the Newton normalization. -/
theorem normalize_middle (v H L : K) (hv : v ≠ 0) (hH : H ≠ 0) (hL : L ≠ 0)
    (h1 : v^2*H^4-1 ≠ 0) (h2 : v^2*H^2+1 ≠ 0) (h3 : H^2+1 ≠ 0) :
    racBe v L L H = v * (1+v⁻¹^2-rise (v⁻¹^2) (H⁻¹^2) (L⁻¹^2)-
      fall (v⁻¹^2) (H⁻¹^2) (L⁻¹^2)) := by
  rw [rise_to_poly v H L hv hH hL h1 h2,fall_to_poly v H L hv hH hL h1 h3]
  unfold risePoly fallPoly racBe
  field_simp
  ring

/-- The Casimir spectral parameter gives the same eigenvalue. -/
theorem normalize_eigen (v Y : K) (hv : v ≠ 0) (hY : Y ≠ 0) :
    racX v Y = v*(eigen (v⁻¹^2) (Y⁻¹^2)+1+v⁻¹^2) := by
  unfold racX eigen
  field_simp
  ring

/-- Forward coefficient at channel zero, without the singular generic ratio. -/
theorem normalize_rise_zero (v L : K) (hv : v ≠ 0) (hL : L ≠ 0)
    (hd : v^2-1 ≠ 0) (hp : v^2+1 ≠ 0) :
    v*rise (v⁻¹^2) 1 (L⁻¹^2) = racAl0 v * (-Q v L*Q v (v^2*L)) := by
  have h4 : -1+v^4 ≠ 0 := by
    rw [show -1+v^4=(v^2-1)*(v^2+1) by ring]
    exact mul_ne_zero hd hp
  unfold rise racAl0 Q
  field_simp [h4]
  linear_combination -(-1+L^2+L^2*v^4-L^4*v^4)*(mul_inv_cancel₀ h4)

/-- Diagonal coefficient at channel zero. -/
theorem normalize_middle_zero (v L : K) (hv : v ≠ 0) (hL : L ≠ 0)
    (hd : v^2-1 ≠ 0) (hp : v^2+1 ≠ 0) :
    racBe0 v L = v*(1+v⁻¹^2-rise (v⁻¹^2) 1 (L⁻¹^2)) := by
  unfold rise racBe0
  field_simp
  ring

#print axioms rise_to_poly
#print axioms fall_to_poly
#print axioms normalize_rise
#print axioms normalize_fall
#print axioms normalize_middle
#print axioms normalize_eigen
#print axioms normalize_rise_zero
#print axioms normalize_middle_zero
end JonesRec.QSeries.RacahNewton
