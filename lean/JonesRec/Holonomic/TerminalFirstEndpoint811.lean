import JonesRec.Holonomic.TerminalFirstState811

/-! Actual first lower and joint-top endpoints of the terminal finite source.
Both first channels retain their top summands. The upper normalization is
proved directly against the genuine first child, for every natural color. -/
namespace JonesRec.Holonomic.TerminalFirstEndpoint811
open QSeries QSeries.RacahNewton TerminalFirstState811 FirstK2PairAction811
open RankFourPrimitive811 RankFourPrimitiveBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def lowerSource2 (v : K) (n : ℕ) (a : Fin 2) : K :=
  LowerFaceState811.negativeClosed v n n*solverBasis v n a

def lowerMatrix4 (v N : K) : Matrix (Fin 4) (Fin 2) K := fun c a =>
  (LowerFaceState811.positiveMatrix v N*basisChange v) (pairBits c).1 a*
    (![1,LowerFaceState811.negativeRatio v N N] : Fin 2 → K) (pairBits c).2

theorem actual_pair_lower (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualPair v n 0 n=(lowerMatrix4 v (v^n)).mulVec (lowerSource2 v n) := by
  unfold actualPair
  rw [LowerFaceState811.positive_state,LowerFaceState811.negative_state v n n le_rfl,
    basis_change v Ore.QGeneric.ne_zero,Matrix.mulVec_mulVec]
  ext c
  fin_cases c <;> simp [lowerMatrix4,lowerSource2,pairVector,pairBits,
    finProdFinEquiv,Fin.divNat,Fin.modNat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem actual_pair_upper_mask (v : K) (n : ℕ) (c : Fin 4) (hc : c≠3) :
    actualPair v n (n+1) n c=0 := by
  fin_cases c
  · simp [actualPair,pairVector,pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat,ChannelState811.vec,TwistedChannel.state,
      TwistedChannel.source_support _ _ _ _ (Nat.lt_succ_self n)]
  · simp [actualPair,pairVector,pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat,ChannelState811.vec,TwistedChannel.state,
      TwistedChannel.source_support _ _ _ _ (Nat.lt_succ_self n)]
  · simp [actualPair,pairVector,pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat,ChannelState811.vec,TwoIndexChannel.state,
      TwoIndexChannel.source_support _ _ _ _ _ (Nat.lt_succ_self n)]
  · exact (hc rfl).elim

private theorem born_leaf (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j=qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

private theorem born_node (v : K) [Ore.QGeneric v] (j k : ℕ) :
    TwoIndexChannel.term false v j k j=qfac v (2*j)*NegativeFace811.leafTerm v k j := by
  unfold TwoIndexChannel.term TwoIndexChannel.weight NegativeFace811.leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  ring

private theorem edge_born (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v n n*qfac v (2*n+2)^2=
      -qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  unfold NewtonSource811.edgeWeight bornWeight
  rw [Nat.sub_self,qfac_zero,mul_one,pow_succ (-1:K) n,show n+n+1=2*n+1 by omega]
  have he : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n:ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> push_cast <;> ring
  rw [he,qfac_succ v n]
  have hq := quantum_generic v (n+1) (n+1) (by omega) le_rfl
  simp only [Nat.cast_add,Nat.cast_one] at hq ⊢
  field_simp [hf n,hf (2*n+1),hq]

theorem actual_upper_child (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v n n*actualPair v n (n+1) n 3=
      -qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*firstChild v n := by
  change NewtonSource811.edgeWeight v n n*
    (TwistedChannel.term true v (n+1) (n+1)*TwoIndexChannel.term false v (n+1) n (n+1))=_
  rw [born_leaf,born_node,show 2*(n+1)=2*n+2 by omega]
  unfold firstChild BirthStratumPrimitive811.child
  linear_combination TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v n (n+1)*(edge_born v n)

theorem actual_upper_contraction (v : K) [Ore.QGeneric v] (n : ℕ) (c : Fin 4 → K) :
    NewtonSource811.edgeWeight v n n*dotProduct c (actualPair v n (n+1) n)=
      -c 3*qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*firstChild v n := by
  have hz (i : Fin 4) (hi : i≠3) : c i*actualPair v n (n+1) n i=0 := by
    rw [actual_pair_upper_mask v n i hi,mul_zero]
  unfold dotProduct
  rw [Finset.sum_eq_single 3 (fun i _ hi => hz i hi) (by simp)]
  linear_combination c 3*(actual_upper_child v n)

#print axioms actual_pair_lower
#print axioms actual_pair_upper_mask
#print axioms actual_upper_child
#print axioms actual_upper_contraction
end
end JonesRec.Holonomic.TerminalFirstEndpoint811
