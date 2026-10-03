import JonesRec.Holonomic.PhysicalSecondCreatedCoefficient811

/-! Rational profile for the genuine newly created second face. The field
identity is bound to the proved quantum coefficient, rather than to an
unproved color transport or an endpoint evaluation of the old index law. -/
namespace JonesRec.Holonomic.PhysicalSecondCreatedRational811
open QSeries PhysicalSecondCreatedCoefficient811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def rationalFaceCoefficient (v N X : K) : K :=
  -(v-v⁻¹)*(1+v^2*N^2)*(v^2*N^2*X-1)/
    ((v^4*N^2-1)*(v^4*N^2*X-1))

theorem rational_profile (v N V : K) (h : RankFourPrimitive811.Regular v N (V^2)) :
    -v^(-2 : ℤ)*Q v (v^2*N^2)*Q v (v*N*V)/
      (Q v (v*N)*Q v (v^2*N)*Q v (v^2*N*V))=
      rationalFaceCoefficient v N (V^2) := by
  have hV : V≠0 := by
    intro hz
    apply h.X_ne
    simp [hz]
  have hd : v-v⁻¹≠0 := by
    have he : (v-v⁻¹)*v=v^2-1 := by
      field_simp [h.v_ne]
    intro hz
    rw [hz,zero_mul] at he
    exact h.quantum he.symm
  have hn1 : (v*N)^2-1≠0 := by convert h.color1 using 1 <;> ring
  have hn2 : (v^2*N)^2-1≠0 := by convert h.color2 using 1 <;> ring
  have hnv : (v^2*N*V)^2-1≠0 := by convert h.mixed using 1 <;> ring
  have hm1 : v*N-(v*N)⁻¹≠0 := by
    have he : (v*N-(v*N)⁻¹)*(v*N)=(v*N)^2-1 := by field_simp [h.v_ne,h.N_ne]
    intro hz
    rw [hz,zero_mul] at he
    exact hn1 he.symm
  have hm2 : v^2*N-(v^2*N)⁻¹≠0 := by
    have he : (v^2*N-(v^2*N)⁻¹)*(v^2*N)=(v^2*N)^2-1 := by field_simp [h.v_ne,h.N_ne]
    intro hz
    rw [hz,zero_mul] at he
    exact hn2 he.symm
  have hmv : v^2*N*V-(v^2*N*V)⁻¹≠0 := by
    have he : (v^2*N*V-(v^2*N*V)⁻¹)*(v^2*N*V)=(v^2*N*V)^2-1 := by
      field_simp [h.v_ne,h.N_ne,hV]
    intro hz
    rw [hz,zero_mul] at he
    exact hnv he.symm
  unfold Q rationalFaceCoefficient
  simp only [zpow_neg,zpow_ofNat]
  field_simp [h.v_ne,h.N_ne,hV,hd,hm1,hm2,hmv,h.color1,h.color2,h.mixed]
  ring

theorem actual_rational_coefficient (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    PhysicalSecondCreated811.faceCoefficient v n k3=
      rationalFaceCoefficient v (v^n) ((v^k3)^2) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hq2 : qn v (2*(n : ℤ)+2)=Q v (v^2*(v^n)^2) := by
    have h := TwistedChannel.qn_sum_nat v hv n n 2
    simp only [zpow_ofNat] at h
    rw [show (n : ℤ)+n+2=2*n+2 by ring] at h
    convert h using 1 <;> congr 1 <;> ring
  have hk1 : qn v ((n : ℤ)+k3+1)=Q v (v*(v^n)*(v^k3)) := by
    simpa only [zpow_ofNat,pow_one] using TwistedChannel.qn_sum_nat v hv n k3 1
  have hn1 : qn v ((n : ℤ)+1)=Q v (v*(v^n)) := by
    simpa only [zpow_ofNat,pow_one,pow_zero,mul_one,Nat.cast_zero,Int.add_zero] using
      TwistedChannel.qn_sum_nat v hv n 0 1
  have hn2 : qn v ((n : ℤ)+2)=Q v (v^2*(v^n)) := by
    simpa only [zpow_ofNat,pow_zero,mul_one,Nat.cast_zero,Int.add_zero] using
      TwistedChannel.qn_sum_nat v hv n 0 2
  have hk2 : qn v ((n : ℤ)+k3+2)=Q v (v^2*(v^n)*(v^k3)) := by
    simpa only [zpow_ofNat] using TwistedChannel.qn_sum_nat v hv n k3 2
  rw [actual_coefficient v n k3 h3,quantum_coefficient_profile v n k3 h3]
  unfold compactQuantumCoefficient
  rw [hq2,hk1,hn1,hn2,hk2]
  exact rational_profile v (v^n) (v^k3) (RankFourPrimitive811.regular_lattice v n k3)

theorem actual_created_terminal12 (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v (n+1) (n+1) k3 0=
      rationalFaceCoefficient v (v^n) ((v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
            (ThirdCoupledSource811.actualTerminalFamily12 v n k3)) := by
  rw [PhysicalSecondCreated811.actual_created_terminal12 v hv n k3 h3,
    actual_rational_coefficient v n k3 h3]

#print axioms rational_profile
#print axioms actual_rational_coefficient
#print axioms actual_created_terminal12
end
end JonesRec.Holonomic.PhysicalSecondCreatedRational811
