import JonesRec.Holonomic.ThirdCoupledSource811

/-! Strict third-index transport of the actual source44, including its
forty finite first-index volume rows and its four genuine birth1 children.
All original incident groups remain in their immutable serialized order. -/
namespace JonesRec.Holonomic.ThirdSourceTailTransport811
open QSeries RankFourPrimitive811 ThirdEndpointSource811 ThirdEndpointBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem node_vec_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state true v n k2 (k3+1))=
      (ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k3) (v^k2)).mulVec
        (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3)) := by
  rw [← ChannelLocalRational811.nodeK_at true v n k3 k2,TwoIndexChannel.state_l]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeK,ChannelState811.upper,Matrix.mulVec]

theorem leaf_vec_k3 (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    ChannelState811.vec (TwistedChannel.state false v n (k3+1))=
      (ChannelLocalRational811.leafKExpanded false v (v^n) (v^k3)).mulVec
        (ChannelState811.vec (TwistedChannel.state false v n k3)) := by
  rw [← ChannelLocalRational811.leafK_at false v n k3,TwistedChannel.state_k]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.leafK,ChannelState811.upper,Matrix.mulVec]

def weightedTailState (v W : K) (n k2 k3 : ℕ) (t : Fin 4) : K :=
  W*NewtonSource811.edgeWeight v n k3*
    LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t)

theorem weighted_tail_k3 (v W : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    weightedTailState v W n k2 (k3+1)=
      (Boundary13State811.tailMatrix v (v^n) (v^k2) (v^k3)).mulVec
        (weightedTailState v W n k2 k3) := by
  have he : NewtonSource811.edgeWeight v n (k3+1)=
      WeightedChannelRational811.indexRatio v (v^n) (v^k3)*NewtonSource811.edgeWeight v n k3 := by
    rw [ChannelNetwork811.edge_index_interior v n k3 hk,
      ← WeightedChannelRational811.indexRatio_at]
    unfold WeightedChannelState811.indexRatio
    ring
  have hn := node_vec_k3 v n k2 k3
  have hl := leaf_vec_k3 v n k3
  ext t
  unfold weightedTailState LowerFaceState811.tail
  rw [he,hn,hl]
  fin_cases t <;>
    simp [Boundary13State811.tailMatrix,Boundary13State811.tailBits,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ,weightedTailState,LowerFaceState811.tail] <;> ring

theorem original_integrand_binding (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (i : Fin 10) (t : Fin 4) :
    originalShape v (v^n) ((v^k1)^2) i*
      WeightedChannelState811.state v n k1 k2 k3
        (Boundary13State811.coordinate (originalIncident i) t)=
      Boundary13State811.state v n k1 k2 k3 (originalIncident i,t) := by
  unfold Boundary13State811.state
  rw [original_shape_binding]

theorem volume_boundary_binding (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (i : Fin 10) (t : Fin 4) :
    source44Volume v n k2 k3 i t=
      ∑ k1 ∈ Finset.range (n+1),
        Boundary13State811.state v n k1 k2 k3 (originalIncident i,t) := by
  unfold source44Volume
  simp only [original_integrand_binding]

theorem actual_volume_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n)
    (i : Fin 10) (t : Fin 4) :
    source44Volume v n k2 (k3+1) i t=
      ∑ d : Fin 4, Boundary13State811.tailMatrix v (v^n) (v^k2) (v^k3) t d*
        source44Volume v n k2 k3 i d := by
  rw [volume_boundary_binding]
  calc
    _ = ∑ k1 ∈ Finset.range (n+1), ∑ d : Fin 4,
        Boundary13State811.tailMatrix v (v^n) (v^k2) (v^k3) t d*
          Boundary13State811.state v n k1 k2 k3 (originalIncident i,d) := by
      apply Finset.sum_congr rfl
      intro k1 _
      exact Boundary13State811.state_k3_fiber v n k1 k2 k3 hk _ t
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [volume_boundary_binding,Finset.mul_sum]

theorem actual_child_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n)
    (t : Fin 4) :
    birth1 v n k2 (k3+1) (Boundary13State811.tailBits t)=
      ∑ d : Fin 4, Boundary13State811.tailMatrix v (v^n) (v^k2) (v^k3) t d*
        birth1 v n k2 k3 (Boundary13State811.tailBits d) := by
  let W := TwistedSource811.scale v n*bornWeight v n*NewtonSource811.edgeWeight v n k2*
    TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1)
  have hb (l : ℕ) (d : Fin 4) :
      birth1 v n k2 l (Boundary13State811.tailBits d)=weightedTailState v W n k2 l d := by
    unfold birth1 weightedTailState W
    ring
  simp_rw [hb]
  exact congrFun (weighted_tail_k3 v W n k2 k3 hk) t

theorem actual_source_component_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k3 < n) (it : Fin 11 × Fin 4) :
    source44 v n k2 (k3+1) it=
      ∑ d : Fin 4, Boundary13State811.tailMatrix v (v^n) (v^k2) (v^k3) it.2 d*
        source44 v n k2 k3 (it.1,d) := by
  by_cases hi : it.1.val < 10
  · simp only [source44,dif_pos hi]
    exact actual_volume_k3 v n k2 k3 hk _ _
  · simp only [source44,dif_neg hi]
    exact actual_child_k3 v n k2 k3 hk _

def sourceMatrix44 (v N V2 V3 : K) : Matrix (Fin 44) (Fin 44) K :=
  fun r c => if (rowCoordinates r).1=(rowCoordinates c).1 then
    Boundary13State811.tailMatrix v N V2 V3 (rowCoordinates r).2 (rowCoordinates c).2 else 0

theorem actual_source_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    serializedSource44 v n k2 (k3+1)=
      (sourceMatrix44 v (v^n) (v^k2) (v^k3)).mulVec (serializedSource44 v n k2 k3) := by
  classical
  ext r
  rw [serializedSource44,actual_source_component_k3 v n k2 k3 hk]
  change _ = ∑ c : Fin 44, sourceMatrix44 v (v^n) (v^k2) (v^k3) r c*
    serializedSource44 v n k2 k3 c
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44)]
  simp [sourceMatrix44,serializedSource44,rowCoordinates,Fintype.sum_prod_type,ite_mul]

#print axioms node_vec_k3
#print axioms leaf_vec_k3
#print axioms weighted_tail_k3
#print axioms original_integrand_binding
#print axioms volume_boundary_binding
#print axioms actual_volume_k3
#print axioms actual_child_k3
#print axioms actual_source_component_k3
#print axioms actual_source_k3
end
end JonesRec.Holonomic.ThirdSourceTailTransport811
