import JonesRec.Holonomic.BirthStratumPrimitive811
import JonesRec.Holonomic.Boundary13State811

/-! Actual tail channels at the third endpoint. Both source coordinates are
single summands. Their top coordinates retain the removed-label factorial,
and the edge factorial contributes the genuine born-stratum outside factor. -/
namespace JonesRec.Holonomic.ThirdEndpointTail811
open QSeries QSeries.RacahNewton RankFourPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem quantum_ne (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    qn v (m : ℤ) ≠ 0 := quantum_generic v m m hm le_rfl

private theorem quantum_one (v : K) [Ore.QGeneric v] : qn v 1 = 1 := by
  have hd : v-v⁻¹ ≠ 0 := by
    intro h
    have hq := quantum_ne v 1 (by omega)
    simp [qn,h] at hq
  simp [qn,hd]

private theorem reciprocal_one (v : K) [Ore.QGeneric v] : rf v 1 = 1 := by
  rw [rf_of_nonneg v (by omega)]
  norm_num only [Int.toNat_one]
  rw [qfac_succ,qfac_zero,one_mul,show ((0:ℕ):ℤ)+1=1 by rfl,quantum_one,inv_one]

theorem node_single_term (p : Bool) (v : K) (n k : ℕ) :
    TwoIndexChannel.source p v n k n=TwoIndexChannel.term p v k n n := by
  unfold TwoIndexChannel.source
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range n, TwoIndexChannel.term p v k n j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact TwoIndexChannel.term_support_right p v k n j (Finset.mem_range.mp hj)
  rw [hz,zero_add]

theorem leaf_single_term (p : Bool) (v : K) (n : ℕ) :
    TwistedChannel.source p v n n=TwistedChannel.term p v n n := by
  unfold TwistedChannel.source
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range n, TwistedChannel.term p v n j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact TwistedChannel.term_support p v n j (Finset.mem_range.mp hj)
  rw [hz,zero_add]

def middleRatio (v : K) (n k : ℕ) : K :=
  v^(-((4:ℤ)*n+4))*qn v ((n:ℤ)+1-k)/
    (qn v (2*(n:ℤ)+3)*qn v ((n:ℤ)+k+1))

def leafRatio (v : K) (n : ℕ) : K :=
  -v^((6:ℤ)*n+6)/qn v (2*(n:ℤ)+3)

theorem middle_source_top (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    TwoIndexChannel.source true v n k n=
      middleRatio v n k*TwoIndexChannel.term true v k n (n+1) := by
  rw [node_single_term,TwoIndexChannel.term_j_forward true v k n n hk le_rfl]
  have hq3 : qn v (2*(n:ℤ)+3) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+3) (by omega)
  have hqk : qn v ((n:ℤ)+k+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+k+1) (by omega)
  have hq1 : qn v (2*(n:ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using quantum_ne v (2*n+1) (by omega)
  have hqd : qn v ((n:ℤ)+1-k) ≠ 0 := by
    convert quantum_ne v (n+1-k) (by omega) using 1 <;> congr 1 <;> omega
  have hp : v^(-((4:ℤ)*n+4))*(v^4*(v^n)^4)=1 := by
    rw [show -((4:ℤ)*n+4)=(-4)*(n:ℤ)+(-4) by ring,TwistedChannel.power_affine v Ore.QGeneric.ne_zero]
    simp only [zpow_neg,zpow_ofNat]
    field_simp [Ore.QGeneric.ne_zero]
  unfold middleRatio TwoIndexChannel.upperRatio TwoIndexChannel.shiftWeight
  simp only [↓reduceIte]
  rw [show (n:ℤ)+n+1=2*n+1 by ring,show (n:ℤ)+1-n=1 by ring,
    quantum_one,show 2*((n:ℤ)+1)+1=2*n+3 by ring]
  field_simp [hq3,hqk,hq1,hqd]
  linear_combination -(TwoIndexChannel.term true v k n n)*hp

theorem leaf_source_top (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.source false v n n=
      leafRatio v n*TwistedChannel.term false v n (n+1) := by
  rw [leaf_single_term,TwistedChannel.term_j_forward false v n n le_rfl]
  have hq3 : qn v (2*(n:ℤ)+3) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+3) (by omega)
  have hq1 : qn v (2*(n:ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using quantum_ne v (2*n+1) (by omega)
  have hp : v^((6:ℤ)*n+6)*(v^(-6:ℤ)*(v^n)^(-6:ℤ))=1 := by
    rw [TwistedChannel.power_affine v Ore.QGeneric.ne_zero]
    simp only [zpow_neg,zpow_ofNat]
    field_simp [Ore.QGeneric.ne_zero]
  unfold leafRatio TwistedChannel.upperRatio TwistedChannel.shiftWeight
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [show (n:ℤ)+n+1=2*n+1 by ring,show (n:ℤ)+1-n=1 by ring,
    quantum_one,show 2*((n:ℤ)+1)+1=2*n+3 by ring]
  field_simp [hq3,hq1]
  simp only [zpow_neg,zpow_ofNat] at hp
  linear_combination -(TwistedChannel.term false v n n)*hp

theorem middle_top_removed (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.term true v k n (n+1)=
      qfac v (2*n+1)*TwistedChannel.term true v k (n+1) := by
  rw [← ChannelBoundary811.positive_term_face v k (n+1)]
  unfold TwoIndexChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero]
  rw [show n+1+n=2*n+1 by omega,show ((n+1:ℕ):ℤ)-n=1 by push_cast; ring,
    reciprocal_one,mul_one]
  have hf := ChannelBoundary811.factorial_reciprocal v (n+1)
  linear_combination -(TwoIndexChannel.weight true v (n+1)*qfac v (n+1+k)*
    qfac v (2*n+1)*rf v (((n+1:ℕ):ℤ)-k)*qn v (2*((n+1:ℕ):ℤ)+1))*hf

theorem leaf_top_removed (p : Bool) (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.term p v n (n+1)=
      qfac v (2*n+1)*TwistedChannel.term p v 0 (n+1) := by
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero]
  rw [show n+1+n=2*n+1 by omega,show ((n+1:ℕ):ℤ)-n=1 by push_cast; ring,
    reciprocal_one,mul_one]
  have hf := ChannelBoundary811.factorial_reciprocal v (n+1)
  linear_combination -(TwistedChannel.weight p v (n+1)*qfac v (2*n+1)*
    qn v (2*((n+1:ℕ):ℤ)+1))*hf

def outsideRatio (v : K) (n : ℕ) : K :=
  -qn v ((n:ℤ)+1)^2/qn v (2*(n:ℤ)+2)

theorem edge_factorial_born (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v n n*qfac v (2*n+1)^2=
      outsideRatio v n*bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq : qn v (2*(n:ℤ)+2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+2) (by omega)
  have hqn : qn v ((n:ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+1) (by omega)
  have he : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n:ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> push_cast <;> ring
  unfold NewtonSource811.edgeWeight outsideRatio bornWeight
  rw [Nat.sub_self,qfac_zero,mul_one,pow_succ (-1:K) n,show n+n+1=2*n+1 by omega]
  rw [he,qfac_succ v n]
  field_simp [hf n,hf (2*n+1),hq,hqn]

def tailRatios (v : K) (n k : ℕ) : Fin 4 → K :=
  ![middleRatio v n k*leafRatio v n,middleRatio v n k,leafRatio v n,1]

def weightedTail (v : K) (n k : ℕ) (t : Fin 4) : K :=
  outsideRatio v n*tailRatios v n k t

theorem actual_tail (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) (t : Fin 4) :
    LowerFaceState811.tail v n k n (Boundary13State811.tailBits t)=
      qfac v (2*n+1)^2*TwistedChannel.term true v k (n+1)*
        TwistedChannel.term false v 0 (n+1)*tailRatios v n k t := by
  fin_cases t <;>
    simp [LowerFaceState811.tail,Boundary13State811.tailBits,ChannelState811.vec,
      TwoIndexChannel.state,TwistedChannel.state,tailRatios,
      middle_source_top v n k hk,leaf_source_top v n,
      middle_top_removed v n k,leaf_top_removed false v n] <;> ring

theorem actual_weighted_tail (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) (t : Fin 4) :
    NewtonSource811.edgeWeight v n n*
      LowerFaceState811.tail v n k n (Boundary13State811.tailBits t)=
      weightedTail v n k t*bornWeight v n*
        TwistedChannel.term true v k (n+1)*TwistedChannel.term false v 0 (n+1) := by
  rw [actual_tail v n k hk t]
  unfold weightedTail
  linear_combination (TwistedChannel.term true v k (n+1)*
    TwistedChannel.term false v 0 (n+1)*tailRatios v n k t)*(edge_factorial_born v n)

#print axioms node_single_term
#print axioms leaf_single_term
#print axioms middle_source_top
#print axioms leaf_source_top
#print axioms middle_top_removed
#print axioms leaf_top_removed
#print axioms edge_factorial_born
#print axioms actual_tail
#print axioms actual_weighted_tail
end
end JonesRec.Holonomic.ThirdEndpointTail811
