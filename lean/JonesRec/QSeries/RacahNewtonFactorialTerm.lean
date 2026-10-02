import JonesRec.QSeries.RacahNewtonFactorial
import JonesRec.QSeries.RacahNewtonGeneric
/-! Factorial representation of the actual Newton summand. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem channel_factorial (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (c k : ℕ) (hk : k ≤ c) (hf : qfac v (c-k) ≠ 0) :
    channel (v^(-2 : ℤ)) (v^(-2*(c : ℤ))) k =
      (-1)^k*(v-v⁻¹)^(2*k)*v^(-((k : ℤ)^2))*qfac v (c+k)/qfac v (c-k) := by
  apply (eq_div_iff hf).mpr
  unfold channel
  rw [show (v^(-2*(c : ℤ)))⁻¹=v^(2*(c : ℤ)) by
    rw [← zpow_neg]; congr 1; ring]
  rw [← zpow_add₀ hv, show (-2 : ℤ)+ -2*c = -2*((c : ℤ)+1) by ring]
  exact paired_poch_factorial v hv hd c k hk

theorem poch_factorial_squared (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0) (k : ℕ) :
    (poch (v^(-2 : ℤ)) (v^(-2 : ℤ)) k)^2 =
      (v-v⁻¹)^(2*k)*v^(-((k : ℤ)^2+k))*(qfac v k)^2 := by
  have hu : (∏ j ∈ Finset.range k, v^(-((j : ℤ)+1)))^2 =
      v^(-((k : ℤ)^2+k)) := by
    rw [pow_two, ← Finset.prod_mul_distrib]
    calc
      _ = ∏ j ∈ Finset.range k, v^(-((2 : ℤ)*j+2)) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [← zpow_add₀ hv]
        congr 1
        ring
      _ = _ := by simpa using linear_power_product v hv 2 k
  rw [poch_factorial v hv hd, mul_pow, mul_pow, hu]
  rw [← pow_mul, Nat.mul_comm k 2]

theorem denominator_factorial (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (n k : ℕ) (hk : k ≤ n)
    (hf : qfac v (n-k)*qfac v (n+1) ≠ 0) :
    denominator (v^(-2 : ℤ)) (v^(-2*(n : ℤ))) k =
      (-1)^k*(v-v⁻¹)^(4*k)*v^(-2*((k : ℤ)^2+k))*(qfac v k)^2*
        qfac v n*qfac v (n+k+1)/(qfac v (n-k)*qfac v (n+1)) := by
  apply (eq_div_iff hf).mpr
  unfold denominator
  rw [poch_factorial_squared v hv hd]
  rw [show (v^(-2*(n : ℤ)))⁻¹=v^(2*(n : ℤ)) by
    rw [← zpow_neg]; congr 1; ring]
  have he : (v^(-2 : ℤ))^2*v^(-2*(n : ℤ)) = v^(-2*((n : ℤ)+2)) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv]
    congr 1
    ring
  rw [he]
  have hp := denominator_pair_factorial v hv hd n k hk
  have hu : v^(-((k : ℤ)^2+k))*v^(-((k : ℤ)^2+k)) =
      v^(-2*((k : ℤ)^2+k)) := by rw [← zpow_add₀ hv]; congr 1; ring
  have hd4 : (v-v⁻¹)^(4*k)=(v-v⁻¹)^(2*k)*(v-v⁻¹)^(2*k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hd4]
  calc
    _ = (v-v⁻¹)^(2*k)*v^(-((k : ℤ)^2+k))*(qfac v k)^2 *
        (poch (v^(-2 : ℤ)) (v^(2*(n : ℤ))) k *
          poch (v^(-2 : ℤ)) (v^(-2*((n : ℤ)+2))) k *
          qfac v (n-k)*qfac v (n+1)) := by ring
    _ = _ := by rw [hp]; rw [← hu]; ring

/-- All units cancel: the Newton term is a signed symmetric factorial ratio. -/
theorem term_factorial (v : K) [Ore.QGeneric v] (n c e k : ℕ)
    (hkn : k ≤ n) (hkc : k ≤ c) (hke : k ≤ e) :
    term (v^(-2 : ℤ)) (v^(-2*(c : ℤ))) (v^(-2*(e : ℤ)))
      (v^(-2*(n : ℤ))) k =
      (-1)^k*qfac v (c+k)*qfac v (e+k)*qfac v (n-k)*qfac v (n+1) /
        (qfac v (c-k)*qfac v (e-k)*(qfac v k)^2*qfac v n*qfac v (n+k+1)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    have hh := quantum_generic v 1 1 (by omega) (by omega)
    simp [qn, hz] at hh
  have hg := quantum_generic v (n+c+e+k+2)
  have hc0 := qfac_ne_zero hg (c-k) (by omega)
  have he0 := qfac_ne_zero hg (e-k) (by omega)
  have hn0 := qfac_ne_zero hg (n-k) (by omega)
  have hn1 := qfac_ne_zero hg (n+1) (by omega)
  have hnk := qfac_ne_zero hg (n+k+1) (by omega)
  have hn := qfac_ne_zero hg n (by omega)
  have hk := qfac_ne_zero hg k (by omega)
  have hu : (v^(-2 : ℤ))^k*v^(-((k : ℤ)^2))*v^(-((k : ℤ)^2)) =
      v^(-2*((k : ℤ)^2+k)) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv, ← zpow_add₀ hv]
    congr 1
    ring
  have hd4 : (v-v⁻¹)^(4*k)=((v-v⁻¹)^(2*k))^2 := by
    rw [← pow_mul]
    congr 1
    omega
  unfold term amplitude
  rw [channel_factorial v hv hd c k hkc hc0,
    channel_factorial v hv hd e k hke he0,
    denominator_factorial v hv hd n k hkn (mul_ne_zero hn0 hn1),
    hd4, ← hu]
  field_simp [hc0, he0, hn0, hn1, hnk, hn, hk, hd, hv]
  have hd' : v^2*v⁻¹-v⁻¹ ≠ 0 := by
    convert hd using 1
    field_simp
  ring_nf
  simp only [mul_assoc, ← mul_pow, inv_mul_cancel₀ hd', one_pow, mul_one]

/-- Complete finite Newton sum, with its genuine channel support. -/
theorem series_factorial (v : K) [Ore.QGeneric v] (n c e : ℕ)
    (hc : c ≤ n) (he : e ≤ n) :
    series (v^(-2 : ℤ)) ((v^(-2 : ℤ))^c) ((v^(-2 : ℤ))^e)
      ((v^(-2 : ℤ))^n) n =
      ∑ k ∈ Finset.range (min c e+1),
        (-1)^k*qfac v (c+k)*qfac v (e+k)*qfac v (n-k)*qfac v (n+1) /
          (qfac v (c-k)*qfac v (e-k)*(qfac v k)^2*qfac v n*qfac v (n+k+1)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq : v^(-2 : ℤ) ≠ 0 := zpow_ne_zero _ hv
  have hs : (∑ k ∈ Finset.range (min c e+1),
      term (v^(-2 : ℤ)) ((v^(-2 : ℤ))^c) ((v^(-2 : ℤ))^e)
        ((v^(-2 : ℤ))^n) k) =
      series (v^(-2 : ℤ)) ((v^(-2 : ℤ))^c) ((v^(-2 : ℤ))^e)
        ((v^(-2 : ℤ))^n) n := by
    unfold series
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hsmall
    have hbig : min c e < k := by simp only [Finset.mem_range] at hsmall; omega
    by_cases hkc : c < k
    · simp only [term, channel_support _ hq c k hkc, mul_zero]
    · have hke : e < k := by omega
      simp only [term, amplitude, channel_support _ hq e k hke, mul_zero, zero_div, zero_mul]
  rw [← hs]
  apply Finset.sum_congr rfl
  intro k hk
  have hbound : k ≤ min c e := by simp only [Finset.mem_range] at hk; omega
  have hp : ∀ a : ℕ, (v^(-2 : ℤ))^a = v^(-2*(a : ℤ)) := by
    intro a
    rw [← zpow_natCast, ← zpow_mul]
  rw [hp c, hp e, hp n]
  exact term_factorial v n c e k (by omega) (by omega) (by omega)

#print axioms series_factorial
#print axioms term_factorial
#print axioms channel_factorial
#print axioms denominator_factorial
end JonesRec.QSeries.RacahNewton
