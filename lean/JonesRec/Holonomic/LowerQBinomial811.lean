import JonesRec.Holonomic.NegativeFace811

/-! The finite q-binomial transform of the actual lower-face summand.
Its regular reciprocal-factorial primitive handles both moving endpoints. -/
namespace JonesRec.Holonomic.LowerQBinomial811
open QSeries QSeries.RacahNewton
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def term (v : K) (j k : ℕ) : K :=
  (-1)^k*v^k*qfac v (j+k)*(rf v (k:ℤ))^2*rf v ((j:ℤ)-k)
def flux (v : K) (j k : ℕ) : K :=
  -((v^(2*j+2)+1)/qn v ((j:ℤ)+1))*(-1)^k*qfac v (j+k)*
    (rf v ((k:ℤ)-1))^2*rf v ((j:ℤ)+1-k)
def sum (v : K) (j : ℕ) : K := ∑ k ∈ Finset.range (j+1), term v j k

private theorem scalar (v A V : K) (hA : A ≠ 0) (hV : V ≠ 0) (hQ : Q v A ≠ 0) :
    ((A^2+1)/Q v A)*(Q v (A*V)*Q v (A/V)+(Q v V)^2)=
      V*(Q v (A*V)+A^2*Q v (A/V)) := by
  have h1 : Q v (A*V)*Q v (A/V)+(Q v V)^2=(Q v A)^2 := by
    unfold Q
    field_simp [hA,hV]
    ring
  have h2 : V*(Q v (A*V)+A^2*Q v (A/V))=(A^2+1)*Q v A := by
    unfold Q
    field_simp [hA,hV]
    ring
  rw [h1,h2]
  field_simp [hQ]

private theorem scalar_at (v : K) [Ore.QGeneric v] (j k : ℕ) :
    ((v^(2*j+2)+1)/qn v ((j:ℤ)+1))*
      (qn v ((j:ℤ)+k+1)*qn v ((j:ℤ)+1-k)+(qn v (k:ℤ))^2)=
      v^k*(qn v ((j:ℤ)+k+1)+v^(2*j+2)*qn v ((j:ℤ)+1-k)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq : qn v ((j:ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_generic v (j+1) (j+1) (by omega) le_rfl
  have hp : v^(2*j+2)=(v^(j+1))^2 := by rw [← pow_mul]; congr 1 <;> omega
  have h0 : qn v ((j:ℤ)+1)=Q v (v^(j+1)) := by
    rw [qn_eq_Q,← Nat.cast_add_one,zpow_natCast]
  have h1 : qn v ((j:ℤ)+k+1)=Q v (v^(j+1)*v^k) := by
    rw [show (j:ℤ)+k+1=((j+1:ℕ):ℤ)+k by push_cast; ring,qn_add v hv]
    simp only [zpow_natCast]
  have h2 : qn v ((j:ℤ)+1-k)=Q v (v^(j+1)/v^k) := by
    rw [qn_eq_Q,zpow_sub₀ hv,← Nat.cast_add_one,zpow_natCast,zpow_natCast]
  have h3 : qn v (k:ℤ)=Q v (v^k) := by rw [qn_eq_Q,zpow_natCast]
  rw [hp,h0,h1,h2,h3]
  exact scalar v (v^(j+1)) (v^k) (pow_ne_zero _ hv) (pow_ne_zero _ hv) (h0 ▸ hq)

theorem primitive_difference (v : K) [Ore.QGeneric v] (j k : ℕ) :
    flux v j (k+1)-flux v j k=term v (j+1) k+v^(2*j+2)*term v j k := by
  have hr : rf v ((j:ℤ)-k)=qn v ((j:ℤ)+1-k)*rf v ((j:ℤ)+1-k) := by
    convert TwistedChannel.rf_prev v ((j:ℤ)+1-k) using 1 <;> congr 1 <;> omega
  unfold flux term
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (k:ℤ)+1-1=k by omega,show (j:ℤ)+1-(k+1)=j-k by omega,
    show j+(k+1)=j+k+1 by omega,show j+1+k=j+k+1 by omega,
    qfac_succ,TwistedChannel.rf_prev v (k:ℤ),hr,pow_succ (-1:K) k]
  simp only [Nat.cast_add]
  linear_combination (-1:K)^k*qfac v (j+k)*(rf v (k:ℤ))^2*
    rf v ((j:ℤ)+1-k)*(scalar_at v j k)

theorem flux_zero (v : K) (j : ℕ) : flux v j 0=0 := by
  simp [flux,rf_of_neg v (by norm_num : (-1:ℤ) < 0)]
theorem flux_upper (v : K) (j : ℕ) : flux v j (j+2)=0 := by
  unfold flux
  rw [rf_of_neg v (by omega : (j:ℤ)+1-(j+2:ℕ) < 0),mul_zero]
theorem term_support (v : K) (j k : ℕ) (hk : j < k) : term v j k=0 := by
  unfold term
  rw [rf_of_neg v (by omega : (j:ℤ)-k < 0),mul_zero]

theorem sum_succ (v : K) [Ore.QGeneric v] (j : ℕ) :
    sum v (j+1) = -v^(2*j+2)*sum v j := by
  have h : (∑ k ∈ Finset.range (j+2), (flux v j (k+1)-flux v j k))=
      ∑ k ∈ Finset.range (j+2), (term v (j+1) k+v^(2*j+2)*term v j k) := by
    apply Finset.sum_congr rfl
    intro k _
    exact primitive_difference v j k
  rw [Finset.sum_range_sub (fun k => flux v j k),flux_upper,flux_zero,
    Finset.sum_add_distrib,← Finset.mul_sum] at h
  have ht : (∑ k ∈ Finset.range (j+2), term v j k)=sum v j := by
    rw [show j+2=(j+1)+1 by omega,Finset.sum_range_succ,term_support v j (j+1) (by omega),add_zero]
    rfl
  rw [ht] at h
  change 0-0=sum v (j+1)+v^(2*j+2)*sum v j at h
  linear_combination -h

theorem closed_sum (v : K) [Ore.QGeneric v] (j : ℕ) :
    sum v j=(-1)^j*v^(j*(j+1)) := by
  induction j with
  | zero => simp [sum,term,rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),qfac_zero]
  | succ j ih =>
    rw [sum_succ,ih,pow_succ (-1:K) j,
      show (j+1)*(j+1+1)=(2*j+2)+j*(j+1) by ring,pow_add]
    ring

#print axioms primitive_difference
#print axioms closed_sum
end
end JonesRec.Holonomic.LowerQBinomial811
