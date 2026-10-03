import JonesRec.Holonomic.LowerFirstQBinomial811
import JonesRec.Holonomic.LowerFirstEndpoint811

/-! The genuine lower self-moment is reduced by its finite reciprocal-
factorial primitive. Its true child, outside scalar and all four tail
coordinates remain actual source definitions throughout. -/
namespace JonesRec.Holonomic.LowerFirstSource811
open QSeries QSeries.RacahNewton LowerFirstState811 LowerFirstEndpoint811
open SecondSourceDirectVolume811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def selfShape (v : K) (k : ℕ) : K := v^2/(v^2*(v^k)^2-1)
def quantumCoefficient (v : K) (n : ℕ) : K :=
  v^((n:ℤ)+3)/((v-v⁻¹)*qn v ((n:ℤ)+2)*qn v (2*(n:ℤ)+3))
def childCoefficient (v N : K) : K :=
  v^7*N^4*(v^2-1)/((v^4*N^2-1)*(v^6*N^4-1))

private theorem quantum_den_ne (v : K) [Ore.QGeneric v] : v-v⁻¹≠0 := by
  intro hz
  have h := quantum_generic v 1 1 (by omega) le_rfl
  simp [qn,hz] at h

theorem actual_self_volume (v : K) (n : ℕ) :
    firstSource8 v n 5=
      ∑ k ∈ Finset.range (n+1), NewtonSource811.edgeWeight v n k*selfShape v k*
        TwistedChannel.term true v k (n+1)*TwoIndexChannel.source false v n k 0 := by
  change firstVolume v n 5=_
  simp [firstVolume,retainedVolume,actualIncident,incidentValues,originalShape,
    originalIncident,Boundary13State811.incident,ChannelState811.vec,TwistedChannel.state,
    TwoIndexChannel.state,selfShape,mul_assoc]

theorem self_rf_weight (v : K) [Ore.QGeneric v] (k : ℕ) :
    v^k*selfShape v k*rf v (k:ℤ)=v/(v-v⁻¹)*rf v ((k:ℤ)+1) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hd := quantum_den_ne v
  have hS := power_minus_ne v 2 (by omega)
  have hV : v^k≠0 := pow_ne_zero _ hv
  have hR : v^2*(v^k)^2-1≠0 := by
    simpa only [pow_mul,pow_add] using power_minus_ne v (2+k*2) (by omega)
  have hR' : v^2*v^(k*2)-1≠0 := by simpa only [pow_mul] using hR
  have hRN : (-1:K)+v^2*v^(k*2)≠0 := by
    simpa only [sub_eq_add_neg,add_comm] using hR'
  have hr : rf v (k:ℤ)=qn v ((k:ℤ)+1)*rf v ((k:ℤ)+1) := by
    convert TwistedChannel.rf_prev v ((k:ℤ)+1) using 1 <;> congr 1 <;> omega
  have hq : qn v ((k:ℤ)+1)=(v*v^k-(v*v^k)⁻¹)/(v-v⁻¹) := by
    rw [qn_eq_Q,zpow_add₀ hv,zpow_natCast,zpow_one,mul_comm]
    rfl
  unfold selfShape
  rw [hr,hq]
  field_simp [hv,hV,hd,hS,hR,hR']
  all_goals
    ring_nf
    field_simp [hRN]
    ring

theorem self_term_binding (v : K) [Ore.QGeneric v] (j k : ℕ) :
    LowerQBinomialSource811.coefficient v k*selfShape v k*TwistedChannel.term true v k j=
      (TwistedChannel.weight true v j*qn v (2*(j:ℤ)+1)*v/(v-v⁻¹))*
        LowerFirstQBinomial811.term v j k := by
  have hr := self_rf_weight v k
  unfold LowerQBinomialSource811.coefficient TwistedChannel.term LowerFirstQBinomial811.term
  linear_combination (-1:K)^k*qfac v (j+k)*rf v (k:ℤ)*rf v ((j:ℤ)-k)*
    TwistedChannel.weight true v j*qn v (2*(j:ℤ)+1)*hr

theorem actual_self_transform (v : K) [Ore.QGeneric v] (n : ℕ) :
    firstSource8 v n 5=LowerQBinomialSource811.prefactor v n*
      (TwistedChannel.weight true v (n+1)*qn v (2*(n:ℤ)+3)*v/(v-v⁻¹))*
        LowerFirstQBinomial811.sum v (n+1) := by
  rw [actual_self_volume]
  unfold LowerFirstQBinomial811.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hn := LowerQBinomialSource811.negative_weight v n k (by
    have := Finset.mem_range.mp hk
    omega)
  have hs := self_term_binding v (n+1) k
  rw [show 2*(((n+1:ℕ):ℤ))+1=2*(n:ℤ)+3 by push_cast; ring] at hs
  linear_combination selfShape v k*TwistedChannel.term true v k (n+1)*hn+
    LowerQBinomialSource811.prefactor v n*hs

/-- The actual lower first self-moment, with both finite primitive endpoints
and the literal born child, for every natural color. -/
theorem actual_self_child_quantum (v : K) [Ore.QGeneric v] (n : ℕ) :
    firstSource8 v n 5=quantumCoefficient v n*firstChild v n := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hd := quantum_den_ne v
  have hS := power_minus_ne v 2 (by omega)
  have hq2 : qn v ((n:ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      quantum_generic v (n+2) (n+2) (by omega) le_rfl
  have hq3 : qn v (2*(n:ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl
  rw [actual_self_transform,LowerFirstQBinomial811.closed_sum,child_closed]
  unfold LowerQBinomialSource811.prefactor TwistedChannel.weight quantumCoefficient
  simp only [↓reduceIte]
  have hs : ((-1:K)^n)^2=1 := by
    rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
    simp
  have he : v^(-(n:ℤ)^2-2*n)*v^((2:ℤ)*(n+1)*(n+1+1))*v=
      v^((n:ℤ)+3)*v^(((n+1:ℕ):ℤ)*(n+1+1)) := by
    calc
      _ = v^(-(n:ℤ)^2-2*n)*v^((2:ℤ)*(n+1)*(n+1+1))*v^(1:ℤ) := by rw [zpow_one]
      _ = _ := by
        rw [← zpow_add₀ hv,← zpow_add₀ hv,← zpow_add₀ hv]
        congr 1
        push_cast
        ring
  push_cast at he ⊢
  field_simp [hv,hd,hS,hq2,hq3]
  rw [hs]
  linear_combination qfac v (2*(n+1))*(rf v ((n:ℤ)+1))^2*he

theorem coefficient_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    quantumCoefficient v n=childCoefficient v (v^n) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hd := quantum_den_ne v
  have hT : v^4*(v^n)^2-1≠0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (4+n*2) (by omega)
  have hC : v^6*(v^n)^4-1≠0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  have hq2 := TwistedChannel.qn_sum_nat v hv n 0 2
  have hq3 := TwistedChannel.qn_sum_nat v hv n n 3
  simp only [Nat.cast_zero,add_zero,zpow_ofNat,pow_zero,mul_one] at hq2 hq3
  unfold quantumCoefficient childCoefficient
  rw [hq2,show 2*(n:ℤ)+3=(n:ℤ)+n+3 by ring,hq3,
    show v^3*v^n*v^n=v^3*(v^n)^2 by ring,
    show v^((n:ℤ)+3)=v^n*v^3 by rw [zpow_add₀ hv,zpow_natCast,zpow_ofNat]]
  unfold Q
  field_simp [hv,hd,hT,hC]

theorem actual_self_child (v : K) [Ore.QGeneric v] (n : ℕ) :
    firstSource8 v n 5=childCoefficient v (v^n)*firstSource8 v n 7 := by
  rw [actual_self_child_quantum,coefficient_at]
  rfl

theorem actual_lower32_self_child (v : K) [Ore.QGeneric v] (n k3 : ℕ) (t : Fin 4) :
    SecondSourceLower811.lowerSource32 v n k3 (5,t)=childCoefficient v (v^n)*
      SecondSourceLower811.lowerSource32 v n k3 (7,t) := by
  rw [actual_lower_source32,actual_lower_source32,actual_self_child]
  ring

theorem actual_lower_family_self_child (v : K) [Ore.QGeneric v] (n k3 : ℕ) (t : Fin 4) :
    ThirdCoupledSource811.actualLowerFamily32 v n k3
        ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32) (5,t))=
      childCoefficient v (v^n)*ThirdCoupledSource811.actualLowerFamily32 v n k3
        ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32) (7,t)) := by
  rw [actual_serialized_lower_source32,actual_serialized_lower_source32]
  simp only [Equiv.symm_apply_apply]
  rw [actual_self_child]
  ring

theorem actual_lower32_contraction (v : K) [Ore.QGeneric v] (n k3 : ℕ) (a : Fin 4 → K) :
    (∑ t : Fin 4, a t*SecondSourceLower811.lowerSource32 v n k3 (5,t))=
      childCoefficient v (v^n)*
        ∑ t : Fin 4, a t*SecondSourceLower811.lowerSource32 v n k3 (7,t) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [actual_lower32_self_child]
  ring

#print axioms actual_self_volume
#print axioms self_rf_weight
#print axioms self_term_binding
#print axioms actual_self_transform
#print axioms actual_self_child_quantum
#print axioms coefficient_at
#print axioms actual_self_child
#print axioms actual_lower32_self_child
#print axioms actual_lower_family_self_child
#print axioms actual_lower32_contraction
end
end JonesRec.Holonomic.LowerFirstSource811
