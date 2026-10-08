import JonesRec.Engine.SixJTable
import JonesRec.Engine.TerminalSum
import JonesRec.QSeries.RacahNewtonPrefactor
/-! Exact normalization of the actual engine tetrahedron to Racah's sum.
No equality with the Newton expansion or annihilation statement is assumed. -/
namespace JonesRec.Engine
open QSeries QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem tet_normalized_racah (A : K) (n c e : ℕ) (hc : c ≤ n) (he : e ≤ n)
    (hf : ∀ k ≤ 2*n+1, qfact A k ≠ 0) :
    tet A n n (2*c) n n (2*e)/(theta A n n (2*c)*theta A n n (2*e)) =
    prefactor (A^2) n c * prefactor (A^2) n e * racS (A^2) n n c e := by
  rw [Table.tet_eq A (j := n) (p := n) (by omega),
    Table.theta_nn A hc,Table.theta_nn A he]
  unfold Table.hpref Table.ezpref prefactor
  simp only [← Table.engine_qfact_eq_sq,
    show n+c-n=c by omega,show n+e-n=e by omega,pow_add]
  have hn := hf n (by omega)
  have hc0 := hf c (by omega)
  have he0 := hf e (by omega)
  have hnc := hf (n-c) (by omega)
  have hne := hf (n-e) (by omega)
  have h2c := hf (2*c) (by omega)
  have h2e := hf (2*e) (by omega)
  have hnc1 := hf (n+c+1) (by omega)
  have hne1 := hf (n+e+1) (by omega)
  have hs (r : ℕ) : ((-1 : K)^r)^2=1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  field_simp
  ring_nf
  simp only [pow_mul,hs,mul_one]

/-- The normalized actual engine source in its factorial/Racah presentation. -/
noncomputable def normalizedRacah (v : K) (n c e : ℕ) : K :=
  prefactor v n c * prefactor v n e * racS v n n c e

/-- Recurrence of the independently proved engine source after the exact
factorial normalization, at every interior positive channel. -/
theorem normalized_racah_recurrence (v : K) (hv : v ≠ 0) {L n c e : ℕ}
    (hg : Generic v L) (hc0 : 0 < c) (hc : c < n) (he : e ≤ n)
    (hL : 6*n+2*c+e+4 ≤ L) :
    racX v (v^e) * normalizedRacah v n c e =
      racAl v (v^n) (v^n) (v^c) *
        (-qn v ((n-c : ℕ) : ℤ)*qn v ((n+c+2 : ℕ) : ℤ)/(qn v ((c+1 : ℕ) : ℤ))^2) *
          normalizedRacah v n (c+1) e +
      racBe v (v^n) (v^n) (v^c) * normalizedRacah v n c e +
      racGa v (v^n) (v^n) (v^c) *
        (-(qn v c)^2/(qn v ((n-c+1 : ℕ) : ℤ)*qn v ((n+c+1 : ℕ) : ℤ))) *
          normalizedRacah v n (c-1) e := by
  have hp := prefactor_ne v hg (c := c+1) (n := n) (by omega) (by omega)
  have hm := prefactor_ne v hg (c := c-1) (n := n) (by omega) (by omega)
  have hnext : (-qn v ((n-c : ℕ) : ℤ)*qn v ((n+c+2 : ℕ) : ℤ)/
      (qn v ((c+1 : ℕ) : ℤ))^2)*normalizedRacah v n (c+1) e =
      prefactor v n c * prefactor v n e * racS v n n (c+1) e := by
    rw [← prefactor_next_ratio v hg hc (by omega)]
    unfold normalizedRacah
    field_simp
  have hprev : (-(qn v c)^2/(qn v ((n-c+1 : ℕ) : ℤ)*
      qn v ((n+c+1 : ℕ) : ℤ)))*normalizedRacah v n (c-1) e =
      prefactor v n c * prefactor v n e * racS v n n (c-1) e := by
    rw [← prefactor_prev_ratio v hg hc0 (by omega) (by omega)]
    unfold normalizedRacah
    field_simp
  have h := racah_rec hv hg (n := n) (p := n) (a := c) (b := e) (by omega) (by omega)
  rw [mul_assoc (racAl _ _ _ _) _ _,hnext,mul_assoc (racGa _ _ _ _) _ _,hprev]
  unfold normalizedRacah
  linear_combination (prefactor v n c * prefactor v n e)*h

/-- Initial engine relation after normalization, proved from racah_rec0. -/
theorem normalized_racah_initial (v : K) (hv : v ≠ 0) {L n e : ℕ}
    (hg : Generic v L) (hn : 0 < n) (he : e ≤ n) (hL : 2*n+3 ≤ L) :
    racX v (v^e) * normalizedRacah v n 0 e =
      racAl0 v * (-qn v n*qn v ((n+2 : ℕ) : ℤ))*normalizedRacah v n 1 e +
      racBe0 v (v^n) * normalizedRacah v n 0 e := by
  have hp := prefactor_ne v hg (c := 1) (n := n) (by omega) (by omega)
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    have hq := hg 1 (by omega) (by omega)
    apply hq
    simp only [qn,hz,div_zero]
  have hq1 : qn v 1=1 := by simp only [qn,zpow_one,zpow_neg_one]; exact div_self hd
  have hr := prefactor_next_ratio v hg (c := 0) (n := n) (by omega) (by omega)
  simp only [Nat.sub_zero,Nat.add_zero,Nat.zero_add,Nat.cast_one,hq1,one_pow,div_one] at hr
  have hnext : (-qn v n*qn v ((n+2 : ℕ) : ℤ))*normalizedRacah v n 1 e =
      prefactor v n 0 * prefactor v n e * racS v n n 1 e := by
    rw [← hr]
    unfold normalizedRacah
    field_simp
  have h := racah_rec0 hv hg (n := n) (b := e) he (by omega)
  rw [mul_assoc (racAl0 _) _ _,hnext]
  unfold normalizedRacah
  linear_combination (prefactor v n 0 * prefactor v n e)*h

/-- The actual normalized tetrahedron has initial row 1/Delta_n. -/
theorem normalized_racah_zero (A : K) (n e : ℕ) (he : e ≤ n)
    (hf : ∀ k ≤ 2*n+1, qfact A k ≠ 0) :
    loop A n * normalizedRacah (A^2) n 0 e = 1 := by
  have hn := hf n (by omega)
  have he0 := hf e (by omega)
  have hne := hf (n-e) (by omega)
  have h2e := hf (2*e) (by omega)
  have ht : theta A n n (2*e) ≠ 0 := by
    rw [Table.theta_nn A he]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hf (n+e+1) (by omega)))
        hne) he0) he0)
      (mul_ne_zero (mul_ne_zero hn h2e) hn)
  have hqn : qint A (n+1) ≠ 0 := by
    have h := hf (n+1) (by omega)
    rw [qfact] at h
    exact (mul_ne_zero_iff.mp h).2
  have hl : loop A n ≠ 0 := by
    unfold loop
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hqn
  have hr := tet_normalized_racah A n 0 e (by omega) he hf
  simp only [Nat.mul_zero] at hr
  unfold normalizedRacah
  rw [← hr,tet_equal_outer_swap A n 0 (2*e),tet_terminal A n e he hn he0 hne h2e,theta_terminal A n hn]
  field_simp

#print axioms tet_normalized_racah
#print axioms normalized_racah_recurrence
#print axioms normalized_racah_initial
#print axioms normalized_racah_zero
end JonesRec.Engine
