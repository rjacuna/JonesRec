import JonesRec.QSeries.RacahNewtonNormalize
import JonesRec.Holonomic.HabiroKernel
/-! Genericity and power substitutions for the engine/Newton comparison. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

theorem generic_power (v : K) [Ore.QGeneric v] (r : ℕ) (hr : 0 < r) : Ore.QGeneric (v^r) := by
  refine ⟨pow_ne_zero _ (Ore.QGeneric.ne_zero (q := v)),?_⟩
  intro k hk
  rw [← pow_mul]
  exact Ore.QGeneric.pow_ne_one (r*k) (Nat.mul_ne_zero (by omega) hk)

theorem generic_inverse (v : K) [Ore.QGeneric v] : Ore.QGeneric v⁻¹ := by
  refine ⟨inv_ne_zero (Ore.QGeneric.ne_zero (q := v)),?_⟩
  intro k hk he
  have h : v^k=1 := by
    rw [inv_pow] at he
    exact inv_eq_one.mp he
  exact Ore.QGeneric.pow_ne_one k hk h

theorem quantum_generic (v : K) [Ore.QGeneric v] (L : ℕ) : Generic v L := by
  letI := generic_power v 2 (by omega)
  intro k hk _
  exact Holonomic.HabiroKernel.qn_nat_ne_zero v k (by omega)

theorem power_minus_ne (v : K) [Ore.QGeneric v] (r : ℕ) (hr : 0 < r) : v^r-1 ≠ 0 :=
  sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one r (by omega))

theorem power_plus_ne (v : K) [Ore.QGeneric v] (r : ℕ) (hr : 0 < r) : v^r+1 ≠ 0 := by
  intro hz
  have he : v^r = -1 := by linear_combination hz
  have hh : v^(r+r)=1 := by rw [pow_add,he]; ring
  exact Ore.QGeneric.pow_ne_one (r+r) (by omega) hh

theorem power_difference_ne (v : K) [Ore.QGeneric v] (a b : ℕ) (hab : a ≠ b) :
    v^a-v^b ≠ 0 := by
  intro hz
  exact hab (Ore.qpow_injective v (sub_eq_zero.mp hz))

/-- All denominator conditions in the forward coefficient match are discharged. -/
theorem powers_rise (v : K) [Ore.QGeneric v] (n c : ℕ) (hc : c ≤ n) :
    v*rise (v⁻¹^2) ((v^c)⁻¹^2) ((v^n)⁻¹^2) =
      racAl v (v^n) (v^n) (v^c) *
        (-qn v ((n-c : ℕ) : ℤ)*qn v ((n+c+2 : ℕ) : ℤ)/(qn v ((c+1 : ℕ) : ℤ))^2) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hd := power_minus_ne v 2 (by omega)
  have h1 : v^2*(v^c)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have h2 : v^2*(v^c)^2+1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_plus_ne v _ (by omega)
  have h3 : v^4*(v^c)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have h4 : v^2*(v^c)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have h := normalize_rise v (v^c) (v^n) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    hd h1 h2 h3 h4
  have hq : v^n/v^c=v^(n-c) := (by simpa only [div_eq_mul_inv] using (pow_sub₀ v hv hc).symm)
  have hp : v^2*v^n*v^c=v^(n+c+2) := by rw [← pow_add,← pow_add]; congr 1; omega
  rw [hq,hp,show v*v^c=v^(c+1) by rw [pow_succ']] at h
  rw [Q_pow_eq,Q_pow_eq,Q_pow_eq] at h
  exact h

theorem inverse_square_power (v : K) (k : ℕ) : (v^k)⁻¹^2 = (v⁻¹^2)^k := by
  rw [← inv_pow,← pow_mul,← pow_mul]
  congr 1
  omega

/-- All backward coefficient conditions are discharged at positive channels. -/
theorem powers_fall (v : K) [Ore.QGeneric v] (n c : ℕ) (hc0 : 0 < c) (hc : c ≤ n) :
    v*fall (v⁻¹^2) ((v^c)⁻¹^2) ((v^n)⁻¹^2) =
      racGa v (v^n) (v^n) (v^c) *
        (-(qn v c)^2/(qn v ((n-c+1 : ℕ) : ℤ)*qn v ((n+c+1 : ℕ) : ℤ))) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have h1 : v^2*(v^c)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have h2 : (v^c)^2+1 ≠ 0 := by
    rw [← pow_mul]
    exact power_plus_ne v _ (by omega)
  have h3 : (v^c)^4-1 ≠ 0 := by
    rw [← pow_mul]
    exact power_minus_ne v _ (by omega)
  have h4 : v^2*(v^n)^2-(v^c)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have h5 : v^2*(v^n)^2*(v^c)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  have h := normalize_fall v (v^c) (v^n) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (power_minus_ne v 2 (by omega)) h1 h2 h3 h4 h5
  have hq : v^n/v^c=v^(n-c) := by
    simpa only [div_eq_mul_inv] using (pow_sub₀ v hv hc).symm
  have hp : v*v^n*v^c=v^(n+c+1) := by
    rw [← pow_succ',← pow_add]
    congr 1
    omega
  rw [mul_div_assoc,hq,show v*v^(n-c)=v^(n-c+1) by rw [pow_succ'],hp] at h
  rw [Q_pow_eq,Q_pow_eq,Q_pow_eq] at h
  exact h

theorem powers_middle (v : K) [Ore.QGeneric v] (n c : ℕ) (hc : 0 < c) :
    racBe v (v^n) (v^n) (v^c) =
      v*(1+v⁻¹^2-rise (v⁻¹^2) ((v^c)⁻¹^2) ((v^n)⁻¹^2)-
        fall (v⁻¹^2) ((v^c)⁻¹^2) ((v^n)⁻¹^2)) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  apply normalize_middle v (v^c) (v^n) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
  · rw [← pow_mul,← pow_add]; exact power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_add]; exact power_plus_ne v _ (by omega)
  · rw [← pow_mul]; exact power_plus_ne v _ (by omega)

theorem powers_rise_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    v*rise (v⁻¹^2) 1 ((v^n)⁻¹^2) =
      racAl0 v * (-qn v n*qn v ((n+2 : ℕ) : ℤ)) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have h := normalize_rise_zero v (v^n) hv (pow_ne_zero _ hv)
    (power_minus_ne v 2 (by omega)) (power_plus_ne v 2 (by omega))
  rw [show v^2*v^n=v^(n+2) by rw [← pow_add]; congr 1; omega,Q_pow_eq,Q_pow_eq] at h
  exact h

theorem powers_middle_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    racBe0 v (v^n) = v*(1+v⁻¹^2-rise (v⁻¹^2) 1 ((v^n)⁻¹^2)) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  exact normalize_middle_zero v (v^n) hv (pow_ne_zero _ hv)
    (power_minus_ne v 2 (by omega)) (power_plus_ne v 2 (by omega))

#print axioms generic_power
#print axioms generic_inverse
#print axioms quantum_generic
#print axioms powers_rise
#print axioms powers_fall
#print axioms powers_middle
#print axioms powers_rise_zero
#print axioms powers_middle_zero
end JonesRec.QSeries.RacahNewton
