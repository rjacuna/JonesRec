import JonesRec.QSeries.TwistedChannel

/-! Interior forward color transitions of the actual channel source.
The restriction k<=n is explicit: no division at a support-creation point. -/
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
end JonesRec.QSeries.TwistedChannel
