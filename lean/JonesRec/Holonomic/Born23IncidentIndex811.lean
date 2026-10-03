import JonesRec.Holonomic.Born23Incident811

/-! Actual selected first-incident transport and the singular terminal face.
The cancelled row defect is bound to the retained actual born23 child. -/
namespace JonesRec.Holonomic.Born23IncidentIndex811
open QSeries QSeries.RacahNewton Born23Incident811 BirthStratumPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def matrixIndex (v : K) (n k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  let m := RankFourPrimitive811.topMultiplier v (v^n) ((v^k)^2)
  !![m*(-TwistedChannel.b0 true v (v^k)/TwistedChannel.b1 true v (v^k)),
     m*(TwistedChannel.chartTop true v k (n+1)/TwistedChannel.b1 true v (v^k));0,m^2]

private theorem negative_index (v : K) [Ore.QGeneric v] (n k : ℕ) :
    NegativeFace811.leafTerm v (k+1) (n+1)=
      RankFourPrimitive811.topMultiplier v (v^n) ((v^k)^2)*NegativeFace811.leafTerm v k (n+1) := by
  rw [← NegativeFace811.term_face,← NegativeFace811.term_face,
    TwoIndexChannel.term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n:ℤ)+1+k+1=(n:ℤ)+k+2 by ring,mul_assoc,
    RankFourPrimitive811.topMultiplier_at]
  ring

private theorem positive_index (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwistedChannel.term true v (k+1) (n+1)=
      RankFourPrimitive811.topMultiplier v (v^n) ((v^k)^2)*TwistedChannel.term true v k (n+1) := by
  rw [TwistedChannel.term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n:ℤ)+1+k+1=(n:ℤ)+k+2 by ring,mul_assoc,
    RankFourPrimitive811.topMultiplier_at]
  ring

theorem selected_index (v : K) [Ore.QGeneric v] (n k : ℕ) :
    selected v n (k+1)=(matrixIndex v n k).mulVec (selected v n k) := by
  ext c
  have hc : c=0 ∨ c=1 := by omega
  rcases hc with rfl | rfl
  · simp only [selected,Matrix.cons_val_zero,matrixIndex,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [TwistedChannel.source_k_chart true v n k,negative_index]
    simp
    ring
  · simp only [selected,Matrix.cons_val_one,Matrix.cons_val_zero,matrixIndex,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    rw [positive_index,negative_index]
    simp
    ring

theorem weighted_index (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    weighted v n (k+1)=Matrix.mulVec
      (fun c d => WeightedChannelState811.indexRatio v n k*matrixIndex v n k c d)
      (weighted v n k) := by
  unfold weighted
  rw [ChannelNetwork811.edge_index_interior v n k hk,selected_index]
  ext c
  unfold WeightedChannelState811.indexRatio
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem upper_selected_zero (v : K) (n : ℕ) : selected v n (n+1) 0=0 := by
  simp [selected,TwistedChannel.source_support true v n (n+1) (by omega)]

/-- An arbitrary literal shifted flux with its cancelled factor displayed
has this exact actual face identity, before any source-mask simplification. -/
theorem actual_index_face (v : K) [Ore.QGeneric v] (n : ℕ)
    (b bs c : Fin 2 → K)
    (hfactor : bs=fun i => ChannelFluxFace811.indexDenominator v n n*c i) :
    dotProduct bs (weighted v n (n+1))-dotProduct b (weighted v n n)=
      dotProduct ((-c) ᵥ* matrixIndex v n n-b) (weighted v n n)+
        (born23Outside v n*NewtonSource811.edgeWeight v n n)*
          dotProduct c (selected v n (n+1)) := by
  exact ChannelFluxFace811.cleared_row_face
    (matrixIndex v n n) (selected v n n) (selected v n (n+1)) b bs c
    (ChannelFluxFace811.indexDenominator v n n)
    (born23Outside v n*NewtonSource811.edgeWeight v n n)
    (born23Outside v n*NewtonSource811.edgeWeight v n (n+1))
    (selected_index v n n) hfactor (ChannelFluxFace811.indexDenominator_face v n)

/-- Only the positive-top/negative-top selected coordinate survives beyond
the original first-index box. The source coordinate vanishes by actual support. -/
theorem face_defect_selected (v : K) (n : ℕ) (c : Fin 2 → K) :
    dotProduct c (selected v n (n+1))=c 1*selected v n (n+1) 1 := by
  simp only [dotProduct,Fin.sum_univ_two,upper_selected_zero,mul_zero,zero_add]

private theorem positive_diagonal (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j=qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

private theorem negative_diagonal (v : K) [Ore.QGeneric v] (j : ℕ) :
    NegativeFace811.leafTerm v j j=qfac v (2*j)*NegativeFace811.leafTerm v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold NegativeFace811.leafTerm
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0:ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -((-1:K)^j*v^(-((j:ℤ)*(j+1)))*qfac v (2*j)*qn v (2*(j:ℤ)+1))*hf

private theorem edge_diagonal_old (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v n n*qfac v (2*n+2)^2=
      -qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*RankFourPrimitive811.bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  unfold NewtonSource811.edgeWeight RankFourPrimitive811.bornWeight
  rw [Nat.sub_self,qfac_zero,mul_one,pow_succ (-1:K) n,show n+n+1=2*n+1 by omega]
  have he : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n:ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> push_cast <;> ring
  rw [he,qfac_succ v n]
  have hq := quantum_generic v (n+1) (n+1) (by omega) le_rfl
  simp only [Nat.cast_add,Nat.cast_one] at hq ⊢
  field_simp [hf n,hf (2*n+1),hq]

/-- The singular transport correction is an actual retained child source,
including its literal outside weight. This identity is valid at every color. -/
theorem face_defect_child (v : K) [Ore.QGeneric v] (n : ℕ) (c : Fin 2 → K) :
    (born23Outside v n*NewtonSource811.edgeWeight v n n)*
      dotProduct c (selected v n (n+1))=
      -qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*c 1*Born23State811.source v n 3 := by
  rw [face_defect_selected]
  simp only [selected,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [positive_diagonal,negative_diagonal,show 2*(n+1)=2*n+2 by omega]
  change _ = -qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*c 1*
    child v (born23Outside v n) n 0
  unfold child
  linear_combination born23Outside v n*c 1*TwistedChannel.term true v 0 (n+1)*
    NegativeFace811.leafTerm v 0 (n+1)*(edge_diagonal_old v n)

theorem actual_index_face_child (v : K) [Ore.QGeneric v] (n : ℕ)
    (b bs c : Fin 2 → K)
    (hfactor : bs=fun i => ChannelFluxFace811.indexDenominator v n n*c i) :
    dotProduct bs (weighted v n (n+1))-dotProduct b (weighted v n n)=
      dotProduct ((-c) ᵥ* matrixIndex v n n-b) (weighted v n n)+
        (-qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*c 1)*Born23State811.source v n 3 := by
  rw [actual_index_face v n b bs c hfactor,face_defect_child]

#print axioms selected_index
#print axioms weighted_index
#print axioms actual_index_face
#print axioms face_defect_selected
#print axioms face_defect_child
#print axioms actual_index_face_child
end
end JonesRec.Holonomic.Born23IncidentIndex811
