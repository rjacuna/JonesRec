import JonesRec.Holonomic.PhysicalSecondCreated811

/-! Compact quantum coefficient of the genuine newly created second face.
The source equality is already proved from the finite channel definition;
only independently nonzero tail factors are canceled here. -/
namespace JonesRec.Holonomic.PhysicalSecondCreatedCoefficient811
open QSeries QSeries.RacahNewton ThirdEndpointTail811 PhysicalSecondCreated811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem quantum_ne (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    qn v (m : ℤ) ≠ 0 := quantum_generic v m m hm le_rfl

def scaleRatio (v : K) (n : ℕ) : K :=
  v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2)

def quantumFaceCoefficient (v : K) (n k3 : ℕ) : K :=
  scaleRatio v n*WeightedChannelState811.edgeColorRatio v n k3/
    (qn v (2*(n : ℤ)+3)*outsideRatio v n*middleRatio v n k3)

theorem middle_source_removed (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    TwoIndexChannel.source true v n n k=
      middleRatio v n k*qfac v (2*n+1)*TwistedChannel.term true v k (n+1) := by
  rw [TwoIndexChannel.source_symm,middle_source_top v n k hk,middle_top_removed]
  ring

theorem outside_ratio_ne (v : K) [Ore.QGeneric v] (n : ℕ) : outsideRatio v n≠0 := by
  have h1 : qn v ((n : ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+1) (by omega)
  have h2 : qn v (2*(n : ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+2) (by omega)
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h1)) h2

theorem middle_ratio_ne (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    middleRatio v n k≠0 := by
  have h1 : qn v ((n : ℤ)+1-k)≠0 := by
    convert quantum_ne v (n+1-k) (by omega) using 1 <;> congr 1 <;> omega
  have h2 : qn v (2*(n : ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+3) (by omega)
  have h3 : qn v ((n : ℤ)+k+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+k+1) (by omega)
  exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ Ore.QGeneric.ne_zero) h1) (mul_ne_zero h2 h3)

private theorem coefficient_core (f e b s t l m o q r : K)
    (hq : q≠0) (ho : o≠0) (hm : m≠0) (h : e*f^2=o*b) :
    (f*(s*e*t*(m*f*l)))*(r/(q*o*m))=(r*s)*(b/q)*t*l := by
  field_simp [hq,ho,hm]
  linear_combination (r*s*t*l)*h

theorem actual_coefficient_cleared (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    (qfac v (2*n+1)*terminalBase v n k3)*quantumFaceCoefficient v n k3=
      createdOutside v n k3 := by
  have hq : qn v (2*(n : ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+3) (by omega)
  unfold terminalBase quantumFaceCoefficient createdOutside
  rw [middle_source_removed v n k3 h3,ChannelNetwork811.scale_color,
    ChannelNetwork811.edge_color v n k3 h3]
  change (qfac v (2*n+1)*(TwistedSource811.scale v n*NewtonSource811.edgeWeight v n n*
    NewtonSource811.edgeWeight v n k3*(middleRatio v n k3*qfac v (2*n+1)*
      TwistedChannel.term true v k3 (n+1))))*
      (scaleRatio v n*WeightedChannelState811.edgeColorRatio v n k3/
        (qn v (2*(n : ℤ)+3)*outsideRatio v n*middleRatio v n k3))=
    (scaleRatio v n*TwistedSource811.scale v n)*
      (RankFourPrimitive811.bornWeight v n/qn v (2*(n : ℤ)+3))*
      (WeightedChannelState811.edgeColorRatio v n k3*NewtonSource811.edgeWeight v n k3)*
      TwistedChannel.term true v k3 (n+1)
  convert coefficient_core (qfac v (2*n+1)) (NewtonSource811.edgeWeight v n n)
    (RankFourPrimitive811.bornWeight v n) (TwistedSource811.scale v n)
    (NewtonSource811.edgeWeight v n k3) (TwistedChannel.term true v k3 (n+1))
    (middleRatio v n k3) (outsideRatio v n) (qn v (2*(n : ℤ)+3))
    (scaleRatio v n*WeightedChannelState811.edgeColorRatio v n k3) hq
    (outside_ratio_ne v n) (middle_ratio_ne v n k3 h3) (edge_factorial_born v n) using 1 <;> ring

theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    faceCoefficient v n k3=quantumFaceCoefficient v n k3 := by
  have hd : qfac v (2*n+1)*terminalBase v n k3≠0 :=
    mul_ne_zero (qfac_ne_zero (quantum_generic v _) _ le_rfl) (terminal_base_ne v n k3 h3)
  exact (div_eq_iff hd).2 (by linear_combination -(actual_coefficient_cleared v n k3 h3))

def compactQuantumCoefficient (v : K) (n k3 : ℕ) : K :=
  -v^(-2 : ℤ)*qn v (2*(n : ℤ)+2)*qn v ((n : ℤ)+k3+1)/
    (qn v ((n : ℤ)+1)*qn v ((n : ℤ)+2)*qn v ((n : ℤ)+k3+2))

theorem quantum_coefficient_profile (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    quantumFaceCoefficient v n k3=compactQuantumCoefficient v n k3 := by
  have hn1 : qn v ((n : ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+1) (by omega)
  have hn2 : qn v ((n : ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using quantum_ne v (n+2) (by omega)
  have hq2 : qn v (2*(n : ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+2) (by omega)
  have hq3 : qn v (2*(n : ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+3) (by omega)
  have hk1 : qn v ((n : ℤ)+k3+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+k3+1) (by omega)
  have hk2 : qn v ((n : ℤ)+k3+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using quantum_ne v (n+k3+2) (by omega)
  have hnk : qn v ((n : ℤ)+1-k3)≠0 := by
    convert quantum_ne v (n+1-k3) (by omega) using 1 <;> congr 1 <;> omega
  have hp : v^(-((4 : ℤ)*n+6))=v^(-2 : ℤ)*v^(-((4 : ℤ)*n+4)) := by
    rw [← zpow_add₀ Ore.QGeneric.ne_zero]
    congr 1
    ring
  have hz : v^(-((4 : ℤ)*n+4))≠0 := zpow_ne_zero _ Ore.QGeneric.ne_zero
  unfold quantumFaceCoefficient compactQuantumCoefficient scaleRatio
    WeightedChannelState811.edgeColorRatio outsideRatio middleRatio
  rw [hp]
  field_simp [hn1,hn2,hq2,hq3,hk1,hk2,hnk,hz]
  all_goals ring

theorem actual_created_terminal16 (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v (n+1) (n+1) k3 0=
      quantumFaceCoefficient v n k3*dotProduct (terminalRow16 v n)
        (SecondSourceTerminalSource811.terminalSource16 v n k3) := by
  rw [PhysicalSecondCreated811.actual_created_terminal16 v n k3 h3,actual_coefficient v n k3 h3]

theorem actual_created_terminal12 (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v (n+1) (n+1) k3 0=
      quantumFaceCoefficient v n k3*dotProduct (serializedTerminalRow16 v n)
        ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
          (ThirdCoupledSource811.actualTerminalFamily12 v n k3)) := by
  rw [PhysicalSecondCreated811.actual_created_terminal12 v hv n k3 h3,actual_coefficient v n k3 h3]

#print axioms middle_source_removed
#print axioms outside_ratio_ne
#print axioms middle_ratio_ne
#print axioms actual_coefficient_cleared
#print axioms actual_coefficient
#print axioms quantum_coefficient_profile
#print axioms actual_created_terminal16
#print axioms actual_created_terminal12
end
end JonesRec.Holonomic.PhysicalSecondCreatedCoefficient811
