import JonesRec.Holonomic.PhysicalFirstColor811

/-! The created physical first-index color face binds to the genuine four
first-born children. The top factorial and its quantum denominator are kept;
the face is not discarded as an out-of-box value of the old sequence. -/
namespace JonesRec.Holonomic.PhysicalFirstBorn811
open QSeries QSeries.RacahNewton RankFourPrimitive811 PhysicalFirstColor811 FirstAxisColorOne811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem leaf_at_top (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v j j = qfac v (2*j)*TwistedChannel.term true v 0 j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwistedChannel.term
  simp only [Nat.add_zero,Nat.cast_zero,sub_zero,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  linear_combination -(TwistedChannel.weight true v j*qfac v (2*j)*qn v (2*(j : ℤ)+1))*hf

private theorem node_at_top (v : K) [Ore.QGeneric v] (j k : ℕ) :
    TwoIndexChannel.term false v j k j = qfac v (2*j)*NegativeFace811.leafTerm v k j := by
  unfold TwoIndexChannel.term TwoIndexChannel.weight NegativeFace811.leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,sub_self,
    rf_of_nonneg v (by omega : (0 : ℤ) ≤ 0),Int.toNat_zero,qfac_zero,inv_one,mul_one]
  rw [show j+j=2*j by omega]
  ring

theorem created_edge (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v (n+1) (n+1)*qfac v (2*n+2)^2 =
      bornWeight v n / qn v (2*(n : ℤ)+3) := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq : qn v (2*(n : ℤ)+3) ≠ 0 := by
    convert quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl using 1 <;> push_cast <;> ring
  have he : qfac v (2*n+3) = qfac v (2*n+2)*qn v (2*(n : ℤ)+3) := by
    convert qfac_succ v (2*n+2) using 1 <;> congr 1 <;> omega
  unfold NewtonSource811.edgeWeight bornWeight
  rw [Nat.sub_self,qfac_zero,show n+1+(n+1)+1=2*n+3 by omega,he]
  field_simp [hf (n+1),hf (2*n+2),hq]

theorem tail_closed_next (v : K) (n k2 k3 : ℕ) :
    TwoIndexChannel.source true v (n+1) k2 k3 * TwistedChannel.source false v (n+1) k3 =
      ∑ t : Fin 4, LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t) := by
  rw [TwoIndexChannel.source_n_succ,TwistedChannel.source_n_succ]
  simp [LowerFaceState811.tail,Boundary13State811.tailBits,ChannelState811.vec,
    TwoIndexChannel.state,TwistedChannel.state,Fin.sum_univ_succ]
  ring

/-- Unscaled two-channel created prefix, reusable by the born color source. -/
theorem actual_created_prefix (v : K) [Ore.QGeneric v] (n k2 : ℕ) :
    NewtonSource811.edgeWeight v (n+1) (n+1) *
      TwistedChannel.source true v (n+1) (n+1) *
      TwoIndexChannel.source false v (n+1) (n+1) k2 =
      (bornWeight v n / qn v (2*(n : ℤ)+3))*
        TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1) := by
  rw [TwistedChannel.source_n_succ,TwoIndexChannel.source_n_succ,
    TwistedChannel.source_support true v n (n+1) (by omega),
    TwoIndexChannel.source_support false v n (n+1) k2 (by omega)]
  simp only [zero_add]
  rw [leaf_at_top,node_at_top,show 2*(n+1)=2*n+2 by omega]
  linear_combination
    (TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1))*created_edge v n

theorem actual_created_face (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) (n+1) k2 k3 =
      TwistedSource811.scale v (n+1)*(bornWeight v n / qn v (2*(n : ℤ)+3))*
        NewtonSource811.edgeWeight v (n+1) k2*NewtonSource811.edgeWeight v (n+1) k3*
        TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1)*
        (TwoIndexChannel.source true v (n+1) k2 k3*TwistedChannel.source false v (n+1) k3) := by
  unfold ChannelNetwork811.term
  linear_combination
    (TwistedSource811.scale v (n+1)*NewtonSource811.edgeWeight v (n+1) k2*
      NewtonSource811.edgeWeight v (n+1) k3*
      TwoIndexChannel.source true v (n+1) k2 k3*TwistedChannel.source false v (n+1) k3) *
      actual_created_prefix v n k2

def faceCoefficient (v : K) (n k2 k3 : ℕ) : K :=
  (v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2))*
    WeightedChannelState811.edgeColorRatio v n k2 *
    WeightedChannelState811.edgeColorRatio v n k3 / qn v (2*(n : ℤ)+3)

/-- The real created face is a selected contraction of the old first-born
source, with its nonzero top quantum denominator visible. -/
theorem actual_created_children (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) (n+1) k2 k3 =
      faceCoefficient v n k2 k3 *
        ∑ t : Fin 4, birth1 v n k2 k3 (Boundary13State811.tailBits t) := by
  rw [actual_created_face,ChannelNetwork811.scale_color,
    ChannelNetwork811.edge_color v n k2 h2,ChannelNetwork811.edge_color v n k3 h3,
    tail_closed_next]
  simp only [faceCoefficient,birth1,WeightedChannelState811.edgeColorRatio,
    Finset.mul_sum,div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Complete first-index physical color readout in genuine old source
coordinates, including all four first-created children. -/
theorem actual_first_box (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k1 ∈ Finset.range (n+2), TwistedSource811.scale v (n+1)*
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
        (∑ i : Fin 10, ∑ t : Fin 4, firstCoefficients v (v^n) i *
          ThirdEndpointSource811.source44Volume v n k2 k3 i t) +
      faceCoefficient v n k2 k3 *
        (∑ t : Fin 4, birth1 v n k2 k3 (Boundary13State811.tailBits t)) := by
  rw [PhysicalFirstColor811.actual_first_box v n k2 k3 h2 h3,
    actual_created_children v n k2 k3 h2 h3]

def firstSourceRow (v : K) (n k2 k3 : ℕ) (it : Fin 11 × Fin 4) : K :=
  if h : it.1.val < 10 then
    remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2)*
      firstCoefficients v (v^n) ⟨it.1.val,h⟩
  else faceCoefficient v n k2 k3

theorem first_source_row_readout (v : K) (n k2 k3 : ℕ) :
    dotProduct (firstSourceRow v n k2 k3) (ThirdEndpointSource811.source44 v n k2 k3) =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2)*
        (∑ i : Fin 10, ∑ t : Fin 4, firstCoefficients v (v^n) i *
          ThirdEndpointSource811.source44Volume v n k2 k3 i t) +
      faceCoefficient v n k2 k3 *
        (∑ t : Fin 4, birth1 v n k2 k3 (Boundary13State811.tailBits t)) := by
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  simp [firstSourceRow,ThirdEndpointSource811.source44,Finset.mul_sum,mul_assoc]

/-- Actual first-integrated physical color row on the complete forty-four
coordinate source, including its four genuine first-created children. -/
theorem actual_first_source_row (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k1 ∈ Finset.range (n+2), TwistedSource811.scale v (n+1)*
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      dotProduct (firstSourceRow v n k2 k3) (ThirdEndpointSource811.source44 v n k2 k3) := by
  rw [first_source_row_readout]
  exact actual_first_box v n k2 k3 h2 h3

#print axioms created_edge
#print axioms tail_closed_next
#print axioms actual_created_prefix
#print axioms actual_created_face
#print axioms actual_created_children
#print axioms actual_first_box
#print axioms first_source_row_readout
#print axioms actual_first_source_row
end
end JonesRec.Holonomic.PhysicalFirstBorn811
