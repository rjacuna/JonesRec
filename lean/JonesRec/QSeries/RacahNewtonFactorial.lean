import JonesRec.QSeries.RacahNewtonProduct
import JonesRec.QSeries.Basic
/-! Exact conversion of Newton Pochhammer products to symmetric q-integers.
This is source algebra; it makes no annihilation assumption. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

theorem one_sub_power_qn (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (m : ℤ) :
    1-v^(-2*m) = (v-v⁻¹)*v^(-m)*qn v m := by
  have hm : v^m ≠ 0 := zpow_ne_zero _ hv
  have he : v^(-2*m) = (v^m)⁻¹*(v^m)⁻¹ := by
    rw [show -2*m = -m + -m by ring, zpow_add₀ hv, zpow_neg]
  rw [he]
  have hq : (v-v⁻¹)*qn v m = v^m-v^(-m) := by
    rw [mul_comm]
    exact (eq_div_iff hd).mp rfl
  rw [mul_right_comm, hq, zpow_neg]
  field_simp [hm]

/-- Every finite Newton product converts, including negative starting indices. -/
theorem poch_qn_product (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (a : ℤ) (k : ℕ) :
    poch (v^(-2 : ℤ)) (v^(-2*a)) k =
      (v-v⁻¹)^k *
        (∏ j ∈ Finset.range k, v^(-(a+(j : ℤ)))) *
        (∏ j ∈ Finset.range k, qn v (a+(j : ℤ))) := by
  unfold poch
  have he : ∀ j : ℕ,
      1-v^(-2*a)*(v^(-2 : ℤ))^j =
        (v-v⁻¹)*v^(-(a+(j : ℤ)))*qn v (a+(j : ℤ)) := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hv]
    rw [show -2*a + (-2 : ℤ)*j = -2*(a+j) by ring]
    exact one_sub_power_qn v hv hd _
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

theorem qfac_product (v : K) (k : ℕ) :
    (∏ j ∈ Finset.range k, qn v ((j : ℤ)+1)) = qfac v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, qfac_succ]

/-- Positive starting slots convert without division or nonzero assumptions. -/
theorem rising_qfac (v : K) (a k : ℕ) :
    (∏ j ∈ Finset.range k, qn v ((a : ℤ)+j+1))*qfac v a = qfac v (a+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    rw [show a+(k+1)=(a+k)+1 by omega, qfac_succ]
    simp only [Nat.cast_add]
    rw [mul_right_comm, ih]

/-- Negative Newton starting slots give falling factorials with their signs. -/
theorem falling_qfac (v : K) (c k : ℕ) (hk : k ≤ c) :
    (∏ j ∈ Finset.range k, qn v (-(c : ℤ)+j))*qfac v (c-k) =
      (-1)^k*qfac v c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hck : c-k=(c-(k+1))+1 := by omega
    have he : -(c : ℤ)+(k : ℤ) = -((c-k : ℕ) : ℤ) := by omega
    rw [Finset.prod_range_succ, he, qn_neg]
    calc
      _ = -(∏ j ∈ Finset.range k, qn v (-(c : ℤ)+j))*
          (qfac v (c-(k+1))*qn v ((c-k : ℕ) : ℤ)) := by ring
      _ = -(∏ j ∈ Finset.range k, qn v (-(c : ℤ)+j))*qfac v (c-k) := by
        conv_rhs => rw [hck, qfac_succ]
        congr 1
        rw [hck]
        rfl
      _ = -((-1)^k*qfac v c) := by
        rw [neg_mul, ih (by omega)]
      _ = _ := by rw [pow_succ]; ring

/-- The ordinary q-Pochhammer is a symmetric factorial times explicit units. -/
theorem poch_factorial (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (k : ℕ) :
    poch (v^(-2 : ℤ)) (v^(-2 : ℤ)) k =
      (v-v⁻¹)^k * (∏ j ∈ Finset.range k, v^(-((j : ℤ)+1))) * qfac v k := by
  have h := poch_qn_product v hv hd 1 k
  simpa only [mul_one, add_comm, qfac_product] using h

theorem linear_power_product (v : K) (hv : v ≠ 0) (h : ℤ) (k : ℕ) :
    (∏ j ∈ Finset.range k, v^(-((2 : ℤ)*j+h))) =
      v^(-((k : ℤ)^2+(h-1)*k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← zpow_add₀ hv]
    congr 1
    push_cast
    ring

theorem odd_power_product (v : K) (hv : v ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, v^(-((2 : ℤ)*j+1))) = v^(-((k : ℤ)^2)) := by
  simpa using linear_power_product v hv 1 k

theorem paired_power_product_offset (v : K) (hv : v ≠ 0) (c k : ℕ) (h : ℤ) :
    (∏ j ∈ Finset.range k, v^(-(-(c : ℤ)+j))) *
      (∏ j ∈ Finset.range k, v^(-((c : ℤ)+h+j))) =
        v^(-((k : ℤ)^2+(h-1)*k)) := by
  rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ j ∈ Finset.range k, v^(-((2 : ℤ)*j+h)) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [← zpow_add₀ hv]
      congr 1
      ring
    _ = _ := linear_power_product v hv h k

/-- Paired Newton products have the same unit for every channel label. -/
theorem paired_power_product (v : K) (hv : v ≠ 0) (c k : ℕ) :
    (∏ j ∈ Finset.range k, v^(-(-(c : ℤ)+j))) *
      (∏ j ∈ Finset.range k, v^(-((c : ℤ)+1+j))) = v^(-((k : ℤ)^2)) := by
  simpa using paired_power_product_offset v hv c k 1

/-- Exact cleared factorial form of a channel's two Newton products. -/
theorem paired_poch_factorial (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (c k : ℕ) (hk : k ≤ c) :
    poch (v^(-2 : ℤ)) (v^(2*(c : ℤ))) k *
      poch (v^(-2 : ℤ)) (v^(-2*((c : ℤ)+1))) k * qfac v (c-k) =
        (-1)^k*(v-v⁻¹)^(2*k)*v^(-((k : ℤ)^2))*qfac v (c+k) := by
  rw [show (2 : ℤ)*c = -2*(-(c : ℤ)) by ring,
    poch_qn_product v hv hd, poch_qn_product v hv hd]
  have hr := rising_qfac v c k
  have hf := falling_qfac v c k hk
  have hp := paired_power_product v hv c k
  have hpair :
      (∏ j ∈ Finset.range k, qn v (-(c : ℤ)+j)) *
      (∏ j ∈ Finset.range k, qn v ((c : ℤ)+1+j)) * qfac v (c-k) =
        (-1)^k*qfac v (c+k) := by
    calc
      _ = (∏ j ∈ Finset.range k, qn v ((c : ℤ)+1+j)) *
          ((∏ j ∈ Finset.range k, qn v (-(c : ℤ)+j))*qfac v (c-k)) := by ring
      _ = _ := by
        rw [hf]
        rw [show (∏ j ∈ Finset.range k, qn v ((c : ℤ)+1+j)) =
          (∏ j ∈ Finset.range k, qn v ((c : ℤ)+j+1)) by
            apply Finset.prod_congr rfl
            intro j _
            congr 1
            ring]
        rw [mul_left_comm, hr]
  rw [show (v-v⁻¹)^(2*k) = (v-v⁻¹)^k*(v-v⁻¹)^k by
    rw [show 2*k=k+k by omega, pow_add]]
  calc
    _ = ((v-v⁻¹)^k*(v-v⁻¹)^k) *
        ((∏ j ∈ Finset.range k, v^(-(-(c : ℤ)+j))) *
          (∏ j ∈ Finset.range k, v^(-((c : ℤ)+1+j)))) *
        ((∏ j ∈ Finset.range k, qn v (-(c : ℤ)+j)) *
          (∏ j ∈ Finset.range k, qn v ((c : ℤ)+1+j)) * qfac v (c-k)) := by ring
    _ = _ := by rw [hp, hpair]; ring

/-- The pair in the Newton denominator has offset two rather than one. -/
theorem denominator_pair_factorial (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (n k : ℕ) (hk : k ≤ n) :
    poch (v^(-2 : ℤ)) (v^(2*(n : ℤ))) k *
      poch (v^(-2 : ℤ)) (v^(-2*((n : ℤ)+2))) k *
        qfac v (n-k)*qfac v (n+1) =
      (-1)^k*(v-v⁻¹)^(2*k)*v^(-((k : ℤ)^2+k))*qfac v n*qfac v (n+k+1) := by
  rw [show (2 : ℤ)*n = -2*(-(n : ℤ)) by ring,
    poch_qn_product v hv hd, poch_qn_product v hv hd]
  have hr := rising_qfac v (n+1) k
  have hf := falling_qfac v n k hk
  have hp := paired_power_product_offset v hv n k 2
  simp only [Nat.cast_add, Nat.cast_one] at hr
  have hpair :
      (∏ j ∈ Finset.range k, qn v (-(n : ℤ)+j)) *
      (∏ j ∈ Finset.range k, qn v ((n : ℤ)+2+j)) *
        qfac v (n-k)*qfac v (n+1) = (-1)^k*qfac v n*qfac v (n+k+1) := by
    calc
      _ = ((∏ j ∈ Finset.range k, qn v (-(n : ℤ)+j))*qfac v (n-k)) *
          ((∏ j ∈ Finset.range k, qn v ((n : ℤ)+2+j))*qfac v (n+1)) := by ring
      _ = _ := by
        rw [hf]
        rw [show (∏ j ∈ Finset.range k, qn v ((n : ℤ)+2+j)) =
          (∏ j ∈ Finset.range k, qn v ((n : ℤ)+1+j+1)) by
            apply Finset.prod_congr rfl
            intro j _
            congr 1
            ring]
        rw [hr]
        rw [show n+1+k=n+k+1 by omega]
  rw [show (v-v⁻¹)^(2*k) = (v-v⁻¹)^k*(v-v⁻¹)^k by
    rw [show 2*k=k+k by omega, pow_add]]
  calc
    _ = ((v-v⁻¹)^k*(v-v⁻¹)^k) *
        ((∏ j ∈ Finset.range k, v^(-(-(n : ℤ)+j))) *
          (∏ j ∈ Finset.range k, v^(-((n : ℤ)+2+j)))) *
        ((∏ j ∈ Finset.range k, qn v (-(n : ℤ)+j)) *
          (∏ j ∈ Finset.range k, qn v ((n : ℤ)+2+j)) *
            qfac v (n-k)*qfac v (n+1)) := by ring
    _ = _ := by rw [hp, hpair]; norm_num; ring

#print axioms denominator_pair_factorial
#print axioms paired_poch_factorial
#print axioms poch_qn_product
#print axioms poch_factorial
#print axioms rising_qfac
#print axioms falling_qfac
end JonesRec.QSeries.RacahNewton
