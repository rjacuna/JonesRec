import JonesRec.QSeries.RacahNewtonNormalize
/-! Factorial prefactors for the independently proved engine Racah sum.
These exact shifts implement its change to the Newton normalization. -/
namespace JonesRec.QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

noncomputable def prefactor (v : K) (n c : ℕ) : K :=
  (-1)^c * qfac v (n-c) * (qfac v c)^2 / qfac v (n+c+1)

/-- Every admissible prefactor is nonzero under quantum-integer genericity. -/
theorem prefactor_ne (v : K) {L n c : ℕ} (hg : Generic v L)
    (hc : c ≤ n) (hL : n+c+1 ≤ L) : prefactor v n c ≠ 0 := by
  unfold prefactor
  exact div_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (qfac_ne_zero hg _ (by omega)))
    (pow_ne_zero _ (qfac_ne_zero hg _ (by omega))))
    (qfac_ne_zero hg _ (by omega))

/-- Forward factorial shift in cleared form. -/
theorem prefactor_succ (v : K) {L n c : ℕ} (hg : Generic v L)
    (hc : c < n) (hL : n+c+2 ≤ L) :
    prefactor v n (c+1)*qn v ((n-c : ℕ) : ℤ)*qn v ((n+c+2 : ℕ) : ℤ) =
      -prefactor v n c*(qn v ((c+1 : ℕ) : ℤ))^2 := by
  have hd0 := qfac_ne_zero hg (n+c+1) (by omega)
  have hd1 := hg (n+c+2) (by omega) hL
  unfold prefactor
  rw [show n-c=(n-(c+1))+1 by omega]
  rw [show n+(c+1)+1=(n+c+1)+1 by omega]
  rw [qfac_succ v (n-(c+1)),qfac_succ v c,qfac_succ v (n+c+1),pow_succ]
  simp only [Nat.cast_add,Nat.cast_one] at *
  rw [show ((n : ℤ)+c+1)+1=(n : ℤ)+c+2 by ring]
  field_simp
  ring_nf at hd1 ⊢
  field_simp [hd1]

/-- Backward factorial shift in cleared form. -/
theorem prefactor_prev (v : K) {L n c : ℕ} (hg : Generic v L)
    (hc0 : 0 < c) (hc : c ≤ n) (hL : n+c+1 ≤ L) :
    prefactor v n c*qn v ((n-c+1 : ℕ) : ℤ)*qn v ((n+c+1 : ℕ) : ℤ) =
      -prefactor v n (c-1)*(qn v c)^2 := by
  have h := prefactor_succ v hg (c := c-1) (n := n) (by omega) (by omega)
  simpa only [show c-1+1=c by omega,show n-(c-1)=n-c+1 by omega,
    show n+(c-1)+2=n+c+1 by omega] using h

/-- Exact forward prefactor quotient used in the engine coefficient match. -/
theorem prefactor_next_ratio (v : K) {L n c : ℕ} (hg : Generic v L)
    (hc : c < n) (hL : n+c+2 ≤ L) :
    prefactor v n c / prefactor v n (c+1) =
      -qn v ((n-c : ℕ) : ℤ)*qn v ((n+c+2 : ℕ) : ℤ)/(qn v ((c+1 : ℕ) : ℤ))^2 := by
  have hp := prefactor_ne v hg (c := c+1) (n := n) (by omega) (by omega)
  have hq := hg (c+1) (by omega) (by omega)
  have h := prefactor_succ v hg hc hL
  simp only [Nat.cast_add,Nat.cast_one] at *
  field_simp
  linear_combination h

/-- Exact backward prefactor quotient used in the engine coefficient match. -/
theorem prefactor_prev_ratio (v : K) {L n c : ℕ} (hg : Generic v L)
    (hc0 : 0 < c) (hc : c ≤ n) (hL : n+c+1 ≤ L) :
    prefactor v n c / prefactor v n (c-1) =
      -(qn v c)^2/(qn v ((n-c+1 : ℕ) : ℤ)*qn v ((n+c+1 : ℕ) : ℤ)) := by
  have hp := prefactor_ne v hg (c := c-1) (n := n) (by omega) (by omega)
  have hq0 := hg (n-c+1) (by omega) (by omega)
  have hq1 := hg (n+c+1) (by omega) hL
  have h := prefactor_prev v hg hc0 hc hL
  simp only [Nat.cast_add,Nat.cast_one] at *
  field_simp
  linear_combination h

#print axioms prefactor_ne
#print axioms prefactor_succ
#print axioms prefactor_prev
#print axioms prefactor_next_ratio
#print axioms prefactor_prev_ratio
end JonesRec.QSeries.RacahNewton
