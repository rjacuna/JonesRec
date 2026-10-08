import JonesRec.Engine.RacahNewtonSource
import JonesRec.QSeries.RacahNewtonGeneric
/-! Comparison of the independently derived engine and Newton recurrences. -/
namespace JonesRec.Engine
open QSeries QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem newton_engine_recurrence (v : K) [Ore.QGeneric v] (n c e : ℕ)
    (hc0 : 0 < c) (hc : c < n) (he : e ≤ n) :
    rise (v⁻¹^2) ((v⁻¹^2)^c) ((v⁻¹^2)^n) * normalizedRacah v n (c+1) e +
      fall (v⁻¹^2) ((v⁻¹^2)^c) ((v⁻¹^2)^n) * normalizedRacah v n (c-1) e =
    (rise (v⁻¹^2) ((v⁻¹^2)^c) ((v⁻¹^2)^n) +
      fall (v⁻¹^2) ((v⁻¹^2)^c) ((v⁻¹^2)^n) +
      eigen (v⁻¹^2) ((v⁻¹^2)^e)) * normalizedRacah v n c e := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hb := powers_rise v n c (by omega)
  have hd := powers_fall v n c hc0 (by omega)
  have hm := powers_middle v n c hc0
  have hx := normalize_eigen v (v^e) hv (pow_ne_zero _ hv)
  simp only [inverse_square_power] at hb hd hm hx
  have hr := normalized_racah_recurrence v hv (quantum_generic v (6*n+2*c+e+4))
    hc0 hc he (by omega)
  rw [← hb,← hd,hm,hx] at hr
  apply mul_left_cancel₀ hv
  linear_combination -hr

theorem newton_engine_initial (v : K) [Ore.QGeneric v] (n e : ℕ)
    (hn : 0 < n) (he : e ≤ n) :
    rise (v⁻¹^2) 1 ((v⁻¹^2)^n) * normalizedRacah v n 1 e =
    (rise (v⁻¹^2) 1 ((v⁻¹^2)^n)+eigen (v⁻¹^2) ((v⁻¹^2)^e)) *
      normalizedRacah v n 0 e := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hb := powers_rise_zero v n
  have hm := powers_middle_zero v n
  have hx := normalize_eigen v (v^e) hv (pow_ne_zero _ hv)
  simp only [inverse_square_power] at hb hm hx
  have hr := normalized_racah_initial v hv (quantum_generic v (2*n+3)) hn he (by omega)
  rw [← hb,hm,hx] at hr
  apply mul_left_cancel₀ hv
  linear_combination -hr

/-- The forward Newton coefficient cannot vanish before the final channel. -/
theorem newton_rise_ne (q : K) [Ore.QGeneric q] (n c : ℕ) (hc : c < n) :
    rise q (q^c) (q^n) ≠ 0 := by
  have hq := Ore.QGeneric.ne_zero (q := q)
  have h1 : 1-q*q^c ≠ 0 := by
    rw [← pow_succ']
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (c+1) (by omega)))
  have h2 := power_difference_ne q n c (by omega)
  have h3 : 1-q^2*q^n*q^c ≠ 0 := by
    rw [← pow_add,← pow_add]
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (2+n+c) (by omega)))
  have h4 : 1-q*(q^c)^2 ≠ 0 := by
    rw [← pow_mul,← pow_succ']
    exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (c*2+1) (by omega)))
  have h5 : 1+q*q^c ≠ 0 := by
    rw [← pow_succ',add_comm]
    exact power_plus_ne q (c+1) (by omega)
  unfold rise
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) h4) h5)

#print axioms newton_engine_recurrence
#print axioms newton_engine_initial
#print axioms newton_rise_ne
end JonesRec.Engine
