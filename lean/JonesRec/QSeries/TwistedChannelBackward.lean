import JonesRec.QSeries.TwistedChannel

/-! Backward color transitions for the actual twisted channel sums.
The denominators are regular at every lattice index, including support creation.
These are source identities, not assumptions about a Jones annihilator. -/
namespace JonesRec.QSeries.TwistedChannel
open RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

noncomputable def backDen (positive : Bool) (v N V : K) : K :=
  if positive then v*(v^4*N^2-1)*(v^4*N^2*V^2-1)/(V^2*(v^2-1))
  else V^2*(v^4*N^2*V^2-1)/(v^3*N^4*(v^2-1))

theorem back_den_algebra (positive : Bool) (v N V : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0) (hd : v^2-1 ≠ 0) :
    backDen positive v N V =
      Q v (v*N/V)*firstCoefficient positive v V (v*N) +
      Q v (v^3*N^2)*(b0 positive v V +
        b1 positive v V*Q v (v^2*N*V)*Q v (v*N/V)) := by
  cases positive <;>
    simp only [backDen,firstCoefficient,b0,b1,Bool.false_eq_true,↓reduceIte,
      zpow_neg,Q] <;>
    field_simp [hv,hN,hV,hd] <;> ring

theorem back_den_ne (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    backDen positive v (v^n) (v^k) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd := power_minus_ne v 2 (by omega)
  have hn : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hnk : v^4*(v^n)^2*(v^k)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  cases positive <;> simp only [backDen,Bool.false_eq_true,↓reduceIte]
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hv)) hnk)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ (pow_ne_zero _ hv))) hd)
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero hv hn) hnk)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hv)) hd)

theorem back_den_indices (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    backDen positive v (v^n) (v^k) = boundaryCoefficient positive v n k +
      qn v (2*(n : ℤ)+3)*(b0 positive v (v^k) +
        b1 positive v (v^k)*qn v ((n : ℤ)+k+2)*qn v ((n : ℤ)+1-k)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have h := back_den_algebra positive v (v^n) (v^k) hv (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (power_minus_ne v 2 (by omega))
  have h3 : qn v (2*(n : ℤ)+3) = Q v (v^3*(v^n)^2) := by
    rw [qn_eq_Q,show 2*(n : ℤ)+3=(n : ℤ)+n+3 by ring,zpow_add₀ hv,
      zpow_add₀ hv]
    simp only [zpow_natCast,zpow_ofNat]
    congr 1
    ring
  have hp := qn_sum_nat v hv n k 2
  have hm := qn_difference_nat v hv n k 1
  norm_num only [zpow_ofNat,zpow_one,pow_one] at hp hm
  have e : (n : ℤ)+1-k=(n : ℤ)-k+1 := by ring
  rw [e,hm,hp,h3]
  unfold boundaryCoefficient
  rw [e,hm,show v^(n+1)=v*v^n by rw [pow_succ']]
  exact h

/-- Resolve the added summand using the higher-color state. Its denominator
never vanishes, so this includes the newly created support point. -/
theorem top_term_backward (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    term positive v k (n+1) = qn v (2*(n : ℤ)+3)*
      (b0 positive v (v^k)*source positive v (n+1) k +
        b1 positive v (v^k)*source positive v (n+1) (k+1)) /
        backDen positive v (v^n) (v^k) := by
  apply (eq_div_iff (back_den_ne positive v n k)).2
  rw [back_den_indices]
  have h := first_flux_boundary positive v k (n+1)
  rw [← first_recurrence positive v n k] at h
  simp only [Nat.cast_add,Nat.cast_one] at h
  rw [show 2*((n : ℤ)+1)+1=2*(n : ℤ)+3 by ring] at h
  rw [source_n_succ,source_n_succ,term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  unfold boundaryCoefficient
  have ep : (n : ℤ)+1+k+1=(n : ℤ)+k+2 := by ring
  rw [ep]
  linear_combination -h

noncomputable def backCorrection (positive : Bool) (v : K) (n k : ℕ) : K :=
  qn v (2*(n : ℤ)+3) /
    backDen positive v (v^n) (v^k) *
      (b0 positive v (v^k)*source positive v (n+1) k +
        b1 positive v (v^k)*source positive v (n+1) (k+1))

/-- The lower-color source is a regular linear combination of the higher
color and its next channel coordinate, for all n,k. -/
theorem color_backward (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    source positive v n k = source positive v (n+1) k - backCorrection positive v n k := by
  have h := top_term_backward positive v n k
  have he : backCorrection positive v n k=term positive v k (n+1) := by
    rw [h]
    unfold backCorrection
    ring
  rw [he,source_n_succ]
  ring

theorem color_backward_next (positive : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    source positive v n (k+1) = source positive v (n+1) (k+1) -
      qn v ((n : ℤ)+k+2)*qn v ((n : ℤ)+1-k)*backCorrection positive v n k := by
  have h := top_term_backward positive v n k
  have he : backCorrection positive v n k=term positive v k (n+1) := by
    rw [h]
    unfold backCorrection
    ring
  rw [he,source_n_succ,term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1+k+1=(n : ℤ)+k+2 by ring]
  ring

#print axioms back_den_ne
#print axioms top_term_backward
#print axioms color_backward
#print axioms color_backward_next
end JonesRec.QSeries.TwistedChannel
