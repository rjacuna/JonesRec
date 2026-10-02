import JonesRec.QSeries.TwoIndexChannelFirst

/-! Actual upper-summand transitions. The cleared identity holds globally;
the divided transition retains its exact support restriction. -/
namespace JonesRec.QSeries.TwoIndexChannel
open RacahNewton
open TwistedChannel (rf_prev)
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem term_j_cleared (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ) :
    term positive v k l (j+1)*qn v (2*(j : ℤ)+1)*
      qn v ((j : ℤ)+1-k)*qn v ((j : ℤ)+1-l) =
    term positive v k l j*shiftWeight positive v (v^j)*
      qn v (2*((j : ℤ)+1)+1)*qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)+l+1) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold term
  rw [weight_succ positive v hv,
    show j+1+k=(j+k)+1 by omega,qfac_succ,
    show j+1+l=(j+l)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  have hk := rf_prev v ((j : ℤ)+1-k)
  have hl := rf_prev v ((j : ℤ)+1-l)
  rw [show (j : ℤ)+1-k-1=(j : ℤ)-k by ring] at hk
  rw [show (j : ℤ)+1-l-1=(j : ℤ)-l by ring] at hl
  rw [hk,hl]
  ring

noncomputable def upperRatio (positive : Bool) (v : K) (k l j : ℕ) : K :=
  shiftWeight positive v (v^j)*qn v (2*((j : ℤ)+1)+1)*
    qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)+l+1)/
    (qn v (2*(j : ℤ)+1)*qn v ((j : ℤ)+1-k)*qn v ((j : ℤ)+1-l))

theorem term_j_forward (positive : Bool) (v : K) [Ore.QGeneric v] (k l j : ℕ)
    (hk : k ≤ j) (hl : l ≤ j) :
    term positive v k l (j+1) = upperRatio positive v k l j*term positive v k l j := by
  have hq : qn v (2*(j : ℤ)+1) ≠ 0 := by
    have h := quantum_generic v (2*j+1) (2*j+1) (by omega) le_rfl
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have hkp : qn v ((j : ℤ)+1-k) ≠ 0 := by
    rw [show (j : ℤ)+1-k=((j+1-k : ℕ) : ℤ) by omega]
    exact quantum_generic v (j+1-k) (j+1-k) (by omega) le_rfl
  have hlp : qn v ((j : ℤ)+1-l) ≠ 0 := by
    rw [show (j : ℤ)+1-l=((j+1-l : ℕ) : ℤ) by omega]
    exact quantum_generic v (j+1-l) (j+1-l) (by omega) le_rfl
  have h := term_j_cleared positive v k l j
  unfold upperRatio
  field_simp [hq,hkp,hlp]
  linear_combination h

/-- The second chart coordinate has a valid divided color shift in the whole
source interior and the next incident-index layer. -/
theorem top_forward (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ)
    (hk : k ≤ n+1) (hl : l ≤ n+1) :
    term positive v k l (n+1+1) =
      upperRatio positive v k l (n+1)*term positive v k l (n+1) :=
  term_j_forward positive v k l (n+1) hk hl

noncomputable def state (positive : Bool) (v : K) (n k l : ℕ) : K × K :=
  (source positive v n k l,term positive v k l (n+1))

/-- First actual incident-index state transport; no support restriction. -/
theorem state_k (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    state positive v n (k+1) l =
      ((-b0 positive v (v^k) (v^l)/b1 positive v (v^k) (v^l))*(state positive v n k l).1 +
        (chartTop positive v k l (n+1)/b1 positive v (v^k) (v^l))*(state positive v n k l).2,
       qn v ((n : ℤ)+1+k+1)*qn v ((n : ℤ)+1-k)*(state positive v n k l).2) := by
  apply Prod.ext
  · exact source_k_chart positive v n k l
  · simp only [state,term_k_succ,Nat.cast_add,Nat.cast_one]
    ring

/-- Second actual incident-index state transport; no support restriction. -/
theorem state_l (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    state positive v n k (l+1) =
      ((-b0 positive v (v^l) (v^k)/b1 positive v (v^l) (v^k))*(state positive v n k l).1 +
        (chartTop positive v l k (n+1)/b1 positive v (v^l) (v^k))*(state positive v n k l).2,
       qn v ((n : ℤ)+1+l+1)*qn v ((n : ℤ)+1-l)*(state positive v n k l).2) := by
  apply Prod.ext
  · exact source_l_chart positive v n k l
  · change term positive v k (l+1) (n+1) = _
    rw [term_symm positive v k (l+1),term_k_succ,term_symm positive v l k]
    simp only [state,Nat.cast_add,Nat.cast_one]
    ring

/-- The color state shift has explicit interior hypotheses. At support creation,
use `term_j_cleared` or the defining top summand, not this divided formula. -/
theorem state_n (positive : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ)
    (hk : k ≤ n+1) (hl : l ≤ n+1) :
    state positive v (n+1) k l =
      ((state positive v n k l).1+(state positive v n k l).2,
       upperRatio positive v k l (n+1)*(state positive v n k l).2) := by
  apply Prod.ext
  · exact source_n_succ positive v n k l
  · exact top_forward positive v n k l hk hl

end JonesRec.QSeries.TwoIndexChannel
