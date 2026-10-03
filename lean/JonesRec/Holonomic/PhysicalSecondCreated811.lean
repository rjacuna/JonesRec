import JonesRec.Holonomic.PhysicalSecondCreatedPrefix811
import JonesRec.Holonomic.TerminalFirstRecovery811

/-! The genuine second face at new color n+1, with k2=n+1. This source is
independent of the canonical same-color second primitive top. The complete
new first box, including its genuine child, is mapped to old terminal16.
The final terminal12 reduction uses only the proved actual recovery. -/
namespace JonesRec.Holonomic.PhysicalSecondCreated811
open QSeries QSeries.RacahNewton PhysicalSecondCreatedPrefix811
open ThirdEndpointSource811 ThirdEndpointTail811 TerminalFirstState811
open SecondSourceTerminalSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem factorial_ne (v : K) [Ore.QGeneric v] (m : ℕ) : qfac v m≠0 :=
  qfac_ne_zero (quantum_generic v m) m le_rfl

private theorem quantum_ne (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    qn v (m : ℤ)≠0 := quantum_generic v m m hm le_rfl

theorem negative_created_middle (v : K) (n k : ℕ) :
    TwoIndexChannel.source false v (n+1) k (n+1)=
      qfac v (2*n+2)*NegativeFace811.leafTerm v k (n+1) := by
  rw [node_single_term]
  unfold TwoIndexChannel.term TwoIndexChannel.weight NegativeFace811.leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show n+1+(n+1)=2*n+2 by omega]
  ring

theorem positive_created_middle (v : K) (n k : ℕ) :
    TwoIndexChannel.source true v (n+1) (n+1) k=
      qfac v (2*n+2)*TwistedChannel.term true v k (n+1) := by
  rw [TwoIndexChannel.source_symm,node_single_term]
  unfold TwoIndexChannel.term TwoIndexChannel.weight TwistedChannel.term TwistedChannel.weight
  simp only [↓reduceIte,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show n+1+(n+1)=2*n+2 by omega]
  ring

def createdOutside (v : K) (n k3 : ℕ) : K :=
  TwistedSource811.scale v (n+1)*
    (RankFourPrimitive811.bornWeight v n/qn v (2*(n : ℤ)+3))*
    NewtonSource811.edgeWeight v (n+1) k3*TwistedChannel.term true v k3 (n+1)

theorem actual_created_point (v : K) [Ore.QGeneric v] (n k1 k3 : ℕ) :
    TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 (n+1) k3=
      createdOutside v n k3*TwistedChannel.source false v (n+1) k3*prefixSummand v n k1 := by
  unfold ChannelNetwork811.term
  rw [negative_created_middle,positive_created_middle]
  unfold createdOutside prefixSummand
  linear_combination (TwistedSource811.scale v (n+1)*NewtonSource811.edgeWeight v (n+1) k1*
    NewtonSource811.edgeWeight v (n+1) k3*TwistedChannel.source true v (n+1) k1*
    NegativeFace811.leafTerm v k1 (n+1)*TwistedChannel.term true v k3 (n+1)*
    TwistedChannel.source false v (n+1) k3)*PhysicalFirstBorn811.created_edge v n

theorem physical_source_readout (v : K) (n k2 k3 : ℕ) :
    serializedSource44 v n k2 k3 0=
      ∑ k1 ∈ Finset.range (n+1),TwistedSource811.scale v n*ChannelNetwork811.term v n k1 k2 k3 := by
  change source44Volume v n k2 k3 0 0=_
  unfold source44Volume
  apply Finset.sum_congr rfl
  intro k1 _
  simp [originalShape,originalIncident,Boundary13State811.coordinate,Boundary13State811.incident,
    Boundary13State811.tailBits,WeightedChannelState811.state,WeightedChannelState811.scalar,
    ChannelState811.tensor,ChannelTensorState.tensorState,ChannelState811.vertices,
    ChannelState811.vec,TwoIndexChannel.state,TwistedChannel.state,
    ChannelNetwork811.term,Fin.prod_univ_succ]
  all_goals ring

theorem actual_created_face (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    serializedSource44 v (n+1) (n+1) k3 0=
      createdOutside v n k3*TwistedChannel.source false v (n+1) k3*
        (∑ k ∈ Finset.range (n+2),prefixSummand v n k) := by
  rw [physical_source_readout]
  simp_rw [actual_created_point]
  rw [Finset.mul_sum]

def terminalBase (v : K) (n k3 : ℕ) : K :=
  TwistedSource811.scale v n*NewtonSource811.edgeWeight v n n*
    NewtonSource811.edgeWeight v n k3*TwoIndexChannel.source true v n n k3

theorem actual_terminal_outside (v : K) (n k3 : ℕ) (d : Fin 2) :
    outside v n k3 d=terminalBase v n k3*ChannelState811.vec (TwistedChannel.state false v n k3) d := by
  unfold outside terminalBase LowerFaceState811.tail
  simp [ChannelState811.vec,TwoIndexChannel.state]
  ring

def terminalRow16 (v : K) (n : ℕ) (ad : Fin 8 × Fin 2) : K := prefixRow v n ad.1

theorem actual_terminal_readout (v : K) (n k3 : ℕ) :
    dotProduct (terminalRow16 v n) (terminalSource16 v n k3)=
      terminalBase v n k3*TwistedChannel.source false v (n+1) k3*
        dotProduct (prefixRow v n) (firstSource8 v n) := by
  unfold dotProduct terminalRow16
  simp only [Fintype.sum_prod_type,actual_terminal_source16,actual_terminal_outside]
  simp [Fin.sum_univ_succ,ChannelState811.vec,TwistedChannel.state,TwistedChannel.source_n_succ]
  ring

/-- A cleared source identity valid for every natural k3. No outside source
is canceled, and no singular interior transport or supplied Cu law is used. -/
theorem actual_created_cleared (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (qfac v (2*n+1)*terminalBase v n k3)*serializedSource44 v (n+1) (n+1) k3 0=
      createdOutside v n k3*dotProduct (terminalRow16 v n) (terminalSource16 v n k3) := by
  rw [actual_created_face,actual_terminal_readout,← actual_complete_prefix]
  ring

theorem terminal_base_ne (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    terminalBase v n k3≠0 := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have he (k : ℕ) : NewtonSource811.edgeWeight v n k≠0 := by
    unfold NewtonSource811.edgeWeight
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (factorial_ne v _))
      (mul_ne_zero (pow_ne_zero _ (factorial_ne v _)) (factorial_ne v _))
  have hs : TwistedSource811.scale v n≠0 := by
    unfold TwistedSource811.scale
    exact div_ne_zero (zpow_ne_zero _ hv) (quantum_ne v (n+1) (by omega))
  have hn : TwoIndexChannel.source true v n n k3≠0 := by
    rw [TwoIndexChannel.source_symm,node_single_term]
    unfold TwoIndexChannel.term TwoIndexChannel.weight
    simp only [↓reduceIte,sub_self,
      rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
    have hr : rf v ((n : ℤ)-k3)≠0 := by
      rw [rf_of_nonneg v (by omega)]
      exact inv_ne_zero (factorial_ne v _)
    have hq : qn v (2*(n : ℤ)+1)≠0 := by
      convert quantum_ne v (2*n+1) (by omega) using 1 <;> push_cast <;> ring
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (zpow_ne_zero _ hv) (factorial_ne v _)) (factorial_ne v _)) hr) hq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (he n)) (he k3)) hn

def faceCoefficient (v : K) (n k3 : ℕ) : K :=
  createdOutside v n k3/(qfac v (2*n+1)*terminalBase v n k3)

theorem actual_created_terminal16 (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    serializedSource44 v (n+1) (n+1) k3 0=
      faceCoefficient v n k3*dotProduct (terminalRow16 v n) (terminalSource16 v n k3) := by
  have hd : qfac v (2*n+1)*terminalBase v n k3≠0 :=
    mul_ne_zero (factorial_ne v _) (terminal_base_ne v n k3 h3)
  unfold faceCoefficient
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hd).2
  linear_combination actual_created_cleared v n k3

def serializedTerminalRow16 (v : K) (n : ℕ) (j : Fin 16) : K :=
  terminalRow16 v n (finProdFinEquiv.symm j)

theorem serialized_readout (v : K) (n k3 : ℕ) :
    dotProduct (serializedTerminalRow16 v n) (serializedTerminalSource16 v n k3)=
      dotProduct (terminalRow16 v n) (terminalSource16 v n k3) := by
  unfold dotProduct serializedTerminalRow16 serializedTerminalSource16
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16)]
  simp

/-- The genuine new second face is an actual selected readout of the old
retained12 source. Transcendence enters solely through the independently
proved recovery of the old terminal16 source. -/
theorem actual_created_terminal12 (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) :
    serializedSource44 v (n+1) (n+1) k3 0=
      faceCoefficient v n k3*dotProduct (serializedTerminalRow16 v n)
        ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
          (ThirdCoupledSource811.actualTerminalFamily12 v n k3)) := by
  rw [← TerminalFirstRecovery811.actual_terminal_matrix_recovery v hv n k3,serialized_readout]
  exact actual_created_terminal16 v n k3 h3

#print axioms negative_created_middle
#print axioms positive_created_middle
#print axioms actual_created_point
#print axioms physical_source_readout
#print axioms actual_created_face
#print axioms actual_terminal_outside
#print axioms actual_terminal_readout
#print axioms actual_created_cleared
#print axioms terminal_base_ne
#print axioms actual_created_terminal16
#print axioms serialized_readout
#print axioms actual_created_terminal12
end
end JonesRec.Holonomic.PhysicalSecondCreated811
