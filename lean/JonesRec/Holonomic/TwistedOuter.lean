import JonesRec.Holonomic.TwistedSource52

/-! Interior ratios of the actual outer factorial source. These identities
are derived from factorials; they assume no recurrence of Jones. -/
namespace JonesRec.Holonomic.TwistedSource52
open QSeries QSeries.RacahNewton QSeries.TwistedChannel
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

noncomputable def indexRatio (v N V : K) : K :=
  -1/(Q v (v*V)^2*Q v (N/V)*Q v (v^2*N*V))

noncomputable def colorRatio (v N V : K) : K :=
  N^(-4 : ℤ)*v^(-6 : ℤ)*Q v (v*N/V)*Q v (v*N) /
    (Q v (v^2*N*V)*Q v (v^2*N))

private theorem quantum_left (v : K) (n r : ℕ) :
    qn v ((n+r : ℕ) : ℤ) = Q v (v^r*v^n) := by
  rw [qn_eq_Q,zpow_natCast,Nat.add_comm n r,pow_add]

theorem outer_index (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    outer v n (k+1) = indexRatio v (v^n) (v^k)*outer v n k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq (m : ℕ) (hm : 0 < m) : qn v (m : ℤ) ≠ 0 :=
    quantum_generic v m m hm le_rfl
  have hminus : Q v (v^n/v^k) = qn v ((n-k : ℕ) : ℤ) := by
    rw [qn_eq_Q,zpow_natCast]
    congr 1
    simpa only [div_eq_mul_inv] using (pow_sub₀ v hv hk.le).symm
  have hplus : Q v (v^2*v^n*v^k) = qn v ((n+k+2 : ℕ) : ℤ) := by
    rw [qn_eq_Q,zpow_natCast,show n+k+2=2+n+k by omega,pow_add,pow_add]
  have hfirst : Q v (v*v^k) = qn v ((k+1 : ℕ) : ℤ) := by
    simpa only [pow_one] using (quantum_left v k 1).symm
  unfold outer indexRatio
  rw [hminus,hplus,hfirst,show n+(k+1)+1=(n+k+1)+1 by omega,qfac_succ v k,
    qfac_succ v (n+k+1),show n-k=(n-(k+1))+1 by omega,qfac_succ v (n-(k+1))]
  simp only [pow_succ]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show ((n-(k+1) : ℕ) : ℤ)+1=((n-k : ℕ) : ℤ) by omega,
    show (n : ℤ)+1=(((n+1 : ℕ) : ℤ)) by push_cast; ring,
    show (k : ℤ)+1=(((k+1 : ℕ) : ℤ)) by push_cast; ring,
    show (n : ℤ)+k+1+1=(((n+k+2 : ℕ) : ℤ)) by push_cast; ring]
  field_simp [hf,hq (n-k) (by omega),hq (k+1) (by omega),hq (n+k+2) (by omega),
    hq (n+1) (by omega)]
  ring_nf
  push_cast
  ring

theorem outer_color (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    outer v (n+1) k = colorRatio v (v^n) (v^k)*outer v n k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq (m : ℕ) (hm : 0 < m) : qn v (m : ℤ) ≠ 0 :=
    quantum_generic v m m hm le_rfl
  have hminus : Q v (v*v^n/v^k) = qn v ((n+1-k : ℕ) : ℤ) := by
    rw [qn_eq_Q]
    rw [show ((n+1-k : ℕ) : ℤ)=((n+1 : ℕ) : ℤ)-(k : ℤ) by omega,
      zpow_sub₀ hv,zpow_natCast,zpow_natCast,pow_succ']
  have hplus : Q v (v^2*v^n*v^k) = qn v ((n+k+2 : ℕ) : ℤ) := by
    rw [qn_eq_Q,zpow_natCast,show n+k+2=2+n+k by omega,pow_add,pow_add]
  have hfirst : Q v (v*v^n) = qn v ((n+1 : ℕ) : ℤ) := by
    simpa only [pow_one] using (quantum_left v n 1).symm
  have hsecond : Q v (v^2*v^n) = qn v ((n+2 : ℕ) : ℤ) :=
    (quantum_left v n 2).symm
  unfold outer colorRatio
  rw [hminus,hplus,hfirst,hsecond,
    show n+1-k=(n-k)+1 by omega,qfac_succ v (n-k),
    show n+1+k+1=(n+k+1)+1 by omega,qfac_succ v (n+k+1)]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show -((2 : ℤ)*(n+1)*(n+1+2)) =
      -((2 : ℤ)*n*(n+2))+(n : ℤ)*(-4)+(-6) by ring,
    zpow_add₀ hv,zpow_add₀ hv,zpow_mul,zpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [show ((n-k : ℕ) : ℤ)+1=(((n+1-k : ℕ) : ℤ)) by omega,
    show (n : ℤ)+1+1=(((n+2 : ℕ) : ℤ)) by push_cast; ring,
    show (n : ℤ)+k+1+1=(((n+k+2 : ℕ) : ℤ)) by push_cast; ring,
    show (n : ℤ)+k+2=(((n+k+2 : ℕ) : ℤ)) by push_cast; ring,
    show (n : ℤ)+2=(((n+2 : ℕ) : ℤ)) by push_cast; ring,
    show (n : ℤ)+1=(((n+1 : ℕ) : ℤ)) by push_cast; ring]
  field_simp [hf,hq (n+1-k) (by omega),hq (n+2) (by omega),
    hq (n+1) (by omega),hq (n+k+2) (by omega)]
  have h1 : qn v ((1+n : ℕ) : ℤ) ≠ 0 := hq (1+n) (by omega)
  ring_nf
  field_simp [h1]

#print axioms outer_index
#print axioms outer_color
end JonesRec.Holonomic.TwistedSource52
