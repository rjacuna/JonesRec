import JonesRec.Holonomic.LowerQBinomial811

/-! A finite reciprocal-factorial primitive for the lower self moment.
The zero and upper fluxes are retained explicitly; the positive j guard
is the actual j=n+1 domain of this source. -/
namespace JonesRec.Holonomic.LowerFirstQBinomial811
open QSeries QSeries.RacahNewton
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def term (v : K) (j k : ℕ) : K :=
  (-1)^k*qfac v (j+k)*rf v (k:ℤ)*rf v ((k:ℤ)+1)*rf v ((j:ℤ)-k)
def flux (v : K) (j k : ℕ) : K :=
  -(-1)^k*qfac v (j+k)*rf v ((k:ℤ)-1)*rf v (k:ℤ)*rf v ((j:ℤ)-k)/
    (qn v (j:ℤ)*qn v ((j:ℤ)+1))
def sum (v : K) (j : ℕ) : K := ∑ k ∈ Finset.range j, term v j k

private theorem quantum_product (v A V : K) (hv : v≠0) (hA : A≠0) (hV : V≠0) :
    Q v (v*A*V)*Q v (A/V)+Q v V*Q v (v*V)=Q v A*Q v (v*A) := by
  unfold Q
  field_simp [hv,hA,hV]
  ring

theorem quantum_balance (v : K) (hv : v≠0) (j k : ℕ) :
    qn v ((j:ℤ)+k+1)*qn v ((j:ℤ)-k)+qn v (k:ℤ)*qn v ((k:ℤ)+1)=
      qn v (j:ℤ)*qn v ((j:ℤ)+1) := by
  have h0 : qn v (j:ℤ)=Q v (v^j) := by rw [qn_eq_Q,zpow_natCast]
  have h1 : qn v ((j:ℤ)+1)=Q v (v*v^j) := by
    rw [qn_eq_Q,zpow_add₀ hv,zpow_natCast,zpow_one,mul_comm]
  have h2 : qn v ((j:ℤ)+k+1)=Q v (v*v^j*v^k) := by
    rw [qn_eq_Q,zpow_add₀ hv,zpow_add₀ hv,zpow_natCast,zpow_natCast,zpow_one]
    congr 1
    ring
  have h3 : qn v ((j:ℤ)-k)=Q v (v^j/v^k) := by
    rw [qn_eq_Q,zpow_sub₀ hv,zpow_natCast,zpow_natCast]
  have h4 : qn v (k:ℤ)=Q v (v^k) := by rw [qn_eq_Q,zpow_natCast]
  have h5 : qn v ((k:ℤ)+1)=Q v (v*v^k) := by
    rw [qn_eq_Q,zpow_add₀ hv,zpow_natCast,zpow_one,mul_comm]
  rw [h0,h1,h2,h3,h4,h5]
  exact quantum_product v (v^j) (v^k) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)

/-- Cleared reciprocal factorials also cover k=0 and k=j. -/
theorem primitive_difference (v : K) [Ore.QGeneric v] (j k : ℕ) (hj : 0<j) :
    flux v j (k+1)-flux v j k=term v j k := by
  have hqj : qn v (j:ℤ)≠0 := quantum_generic v j j hj le_rfl
  have hqjp : qn v ((j:ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_generic v (j+1) (j+1) (by omega) le_rfl
  have hr : rf v (k:ℤ)=qn v ((k:ℤ)+1)*rf v ((k:ℤ)+1) := by
    convert TwistedChannel.rf_prev v ((k:ℤ)+1) using 1 <;> congr 1 <;> omega
  unfold flux term
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (k:ℤ)+1-1=k by omega,show j+(k+1)=j+k+1 by omega,qfac_succ,
    pow_succ (-1:K) k,
    show (j:ℤ)-(k+1)=((j:ℤ)-k)-1 by omega,
    TwistedChannel.rf_prev v ((j:ℤ)-k),TwistedChannel.rf_prev v (k:ℤ)]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [hr]
  rw [← sub_div]
  apply (div_eq_iff (mul_ne_zero hqj hqjp)).mpr
  linear_combination (-1:K)^k*qfac v (j+k)*(rf v ((k:ℤ)+1))^2*qn v ((k:ℤ)+1)*
    rf v ((j:ℤ)-k)*(quantum_balance v Ore.QGeneric.ne_zero j k)

theorem flux_zero (v : K) (j : ℕ) : flux v j 0=0 := by
  simp [flux,rf_of_neg v (by norm_num : (-1:ℤ)<0)]

theorem flux_upper (v : K) [Ore.QGeneric v] (j : ℕ) (hj : 0<j) :
    flux v j j=-term v j j := by
  have hqj : qn v (j:ℤ)≠0 := quantum_generic v j j hj le_rfl
  have hqjp : qn v ((j:ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_generic v (j+1) (j+1) (by omega) le_rfl
  have hr : rf v (j:ℤ)=qn v ((j:ℤ)+1)*rf v ((j:ℤ)+1) := by
    convert TwistedChannel.rf_prev v ((j:ℤ)+1) using 1 <;> congr 1 <;> omega
  unfold flux term
  rw [TwistedChannel.rf_prev v (j:ℤ),hr]
  field_simp [hqj,hqjp]

theorem finite_sum (v : K) [Ore.QGeneric v] (j : ℕ) (hj : 0<j) :
    sum v j=-term v j j := by
  unfold sum
  have hs : (∑ k ∈ Finset.range j, term v j k)=
      ∑ k ∈ Finset.range j, (flux v j (k+1)-flux v j k) := by
    apply Finset.sum_congr rfl
    intro k _
    exact (primitive_difference v j k hj).symm
  rw [hs,Finset.sum_range_sub,flux_zero,sub_zero,flux_upper v j hj]

theorem closed_sum (v : K) [Ore.QGeneric v] (n : ℕ) :
    sum v (n+1)=(-1)^n*qfac v (2*(n+1))*(rf v ((n+1:ℕ):ℤ))^2/
      qn v ((n:ℤ)+2) := by
  have hq : qn v ((n:ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using quantum_generic v (n+2) (n+2) (by omega) le_rfl
  rw [finite_sum v (n+1) (by omega)]
  unfold term
  rw [pow_succ (-1:K) n]
  simp only [sub_self,rf_of_nonneg v (by omega : (0:ℤ)≤0),Int.toNat_zero,
    qfac_zero,inv_one,mul_one]
  have hr : rf v (((n+1:ℕ):ℤ))=qn v ((n:ℤ)+2)*rf v (((n+1:ℕ):ℤ)+1) := by
    convert TwistedChannel.rf_prev v ((n:ℤ)+2) using 1 <;> congr 1 <;> omega
  rw [show n+1+(n+1)=2*(n+1) by omega]
  apply (eq_div_iff hq).mpr
  linear_combination -(-1:K)^n*qfac v (2*(n+1))*rf v (((n+1:ℕ):ℤ))*hr

#print axioms quantum_balance
#print axioms primitive_difference
#print axioms flux_zero
#print axioms flux_upper
#print axioms finite_sum
#print axioms closed_sum
end
end JonesRec.Holonomic.LowerFirstQBinomial811
