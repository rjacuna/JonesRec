import JonesRec.QSeries.TwistedChannel

/-! Forward color transitions and the actual rank-two channel state.
Divided transitions retain their support restrictions. The index state
transport and cleared upper-summand identity hold globally. -/
namespace JonesRec.QSeries.TwistedChannel
open RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem first_coefficient_ne (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    firstCoefficient positive v (v^k) (v^(n+1)) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^(n+1) ≠ 0 := pow_ne_zero _ hv
  have hV : v^k ≠ 0 := pow_ne_zero _ hv
  have hd : (v^(n+1))^2-1 ≠ 0 := by
    rw [← pow_mul]
    exact power_minus_ne v _ (by omega)
  cases positive <;> simp only [firstCoefficient,Bool.false_eq_true,↓reduceIte]
  · apply_rules [mul_ne_zero,pow_ne_zero,neg_ne_zero.mpr]
  · exact mul_ne_zero (div_ne_zero (zpow_ne_zero _ hN) hV) hd

theorem boundary_coefficient_ne (positive : Bool) (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k ≤ n) : boundaryCoefficient positive v n k ≠ 0 := by
  unfold boundaryCoefficient
  apply mul_ne_zero _ (first_coefficient_ne positive v n k)
  rw [show (n : ℤ)+1-k=((n+1-k : ℕ) : ℤ) by omega]
  exact quantum_generic v (n+1-k) (n+1-k) (by omega) le_rfl

noncomputable def forwardCorrection (positive : Bool) (v : K) (n k : ℕ) : K :=
  qn v (2*(n : ℤ)+3)/boundaryCoefficient positive v n k *
    (b0 positive v (v^k)*source positive v n k +
      b1 positive v (v^k)*source positive v n (k+1))

theorem top_term_forward (positive : Bool) (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k ≤ n) :
    term positive v k (n+1) = forwardCorrection positive v n k := by
  have h := first_flux_boundary positive v k (n+1)
  rw [← first_recurrence positive v n k] at h
  simp only [Nat.cast_add,Nat.cast_one] at h
  rw [show 2*((n : ℤ)+1)+1=2*(n : ℤ)+3 by ring] at h
  unfold forwardCorrection
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (boundary_coefficient_ne positive v n k hk)).2
  unfold boundaryCoefficient
  linear_combination -h

theorem color_forward (positive : Bool) (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k ≤ n) :
    source positive v (n+1) k = source positive v n k+forwardCorrection positive v n k := by
  rw [source_n_succ,top_term_forward positive v n k hk]

theorem color_forward_next (positive : Bool) (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k ≤ n) :
    source positive v (n+1) (k+1) = source positive v n (k+1) +
      qn v ((n : ℤ)+k+2)*qn v ((n : ℤ)+1-k)*forwardCorrection positive v n k := by
  rw [source_n_succ,term_k_succ,top_term_forward positive v n k hk]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1+k+1=(n : ℤ)+k+2 by ring]
  ring

#print axioms boundary_coefficient_ne
#print axioms color_forward
#print axioms color_forward_next
theorem b1_ne (positive : Bool) (v : K) [Ore.QGeneric v] (k : ℕ) :
    b1 positive v (v^k) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega))
  cases positive <;> simp only [b1,Bool.false_eq_true,↓reduceIte]
  all_goals apply_rules [mul_ne_zero,pow_ne_zero]

noncomputable def chartTop (positive : Bool) (v : K) (k j : ℕ) : K :=
  qn v ((j : ℤ)-k)*
    firstCoefficient positive v (v^k) (v^j)/qn v (2*(j : ℤ)+1)

theorem first_flux_eq_top (positive : Bool) (v : K) [Ore.QGeneric v] (k j : ℕ) :
    firstFlux positive v k j = chartTop positive v k j*term positive v k j := by
  have hq : qn v (2*(j : ℤ)+1) ≠ 0 := by
    have h := quantum_generic v (2*j+1) (2*j+1) (by omega) le_rfl
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have h := first_flux_boundary positive v k j
  unfold chartTop
  apply (mul_right_cancel₀ hq)
  field_simp [hq]
  linear_combination h

/-- The actual rank-two source chart, valid also on the moving support diagonal.
The only division is by b1 and the odd quantum integer, which never vanish. -/
theorem source_k_chart (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    source positive v n (k+1) =
      (-b0 positive v (v^k)/b1 positive v (v^k))*source positive v n k +
      (chartTop positive v k (n+1)/b1 positive v (v^k))*term positive v k (n+1) := by
  have h := first_recurrence positive v n k
  rw [first_flux_eq_top] at h
  have hb := b1_ne positive v k
  field_simp [hb]
  linear_combination h


theorem term_j_cleared (positive : Bool) (v : K) [Ore.QGeneric v] (k j : ℕ) :
    term positive v k (j+1)*qn v (2*(j : ℤ)+1)*
      qn v ((j : ℤ)+1-k) =
    term positive v k j*shiftWeight positive v (v^j)*
      qn v (2*((j : ℤ)+1)+1)*qn v ((j : ℤ)+k+1) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold term
  rw [weight_succ positive v hv,
    show j+1+k=(j+k)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  have hk := rf_prev v ((j : ℤ)+1-k)
  rw [show (j : ℤ)+1-k-1=(j : ℤ)-k by ring] at hk
  rw [hk]
  ring

noncomputable def upperRatio (positive : Bool) (v : K) (k j : ℕ) : K :=
  shiftWeight positive v (v^j)*qn v (2*((j : ℤ)+1)+1)*
    qn v ((j : ℤ)+k+1)/
    (qn v (2*(j : ℤ)+1)*qn v ((j : ℤ)+1-k))

theorem term_j_forward (positive : Bool) (v : K) [Ore.QGeneric v] (k j : ℕ)
    (hk : k ≤ j) :
    term positive v k (j+1) = upperRatio positive v k j*term positive v k j := by
  have hq : qn v (2*(j : ℤ)+1) ≠ 0 := by
    have h := quantum_generic v (2*j+1) (2*j+1) (by omega) le_rfl
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have hkp : qn v ((j : ℤ)+1-k) ≠ 0 := by
    rw [show (j : ℤ)+1-k=((j+1-k : ℕ) : ℤ) by omega]
    exact quantum_generic v (j+1-k) (j+1-k) (by omega) le_rfl
  have h := term_j_cleared positive v k j
  unfold upperRatio
  field_simp [hq,hkp]
  linear_combination h

/-- The second chart coordinate has a valid divided color shift in the whole
source interior and the next incident-index layer. -/
theorem top_forward (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k ≤ n+1) :
    term positive v k (n+1+1) =
      upperRatio positive v k (n+1)*term positive v k (n+1) :=
  term_j_forward positive v k (n+1) hk

noncomputable def state (positive : Bool) (v : K) (n k : ℕ) : K × K :=
  (source positive v n k,term positive v k (n+1))

/-- First actual incident-index state transport; no support restriction. -/
theorem state_k (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    state positive v n (k+1) =
      ((-b0 positive v (v^k)/b1 positive v (v^k))*(state positive v n k).1 +
        (chartTop positive v k (n+1)/b1 positive v (v^k))*(state positive v n k).2,
       qn v ((n : ℤ)+1+k+1)*qn v ((n : ℤ)+1-k)*(state positive v n k).2) := by
  apply Prod.ext
  · exact source_k_chart positive v n k
  · simp only [state,term_k_succ,Nat.cast_add,Nat.cast_one]
    ring

/-- The color state shift has explicit interior hypotheses. At support creation,
use `term_j_cleared` or the defining top summand, not this divided formula. -/
theorem state_n (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k ≤ n+1) :
    state positive v (n+1) k =
      ((state positive v n k).1+(state positive v n k).2,
       upperRatio positive v k (n+1)*(state positive v n k).2) := by
  apply Prod.ext
  · exact source_n_succ positive v n k
  · exact top_forward positive v n k hk

#print axioms b1_ne
#print axioms source_k_chart
#print axioms term_j_cleared
#print axioms state_k
#print axioms state_n
end JonesRec.QSeries.TwistedChannel
