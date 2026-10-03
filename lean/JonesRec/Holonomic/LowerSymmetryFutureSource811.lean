import JonesRec.Holonomic.ThirdEndpointSource811

/-! The actual second-axis future source before its edge weight is applied.

The natural subtraction in `edgeWeight` does not make the value at n+1 zero.
The future quantum factor must first be canceled inside the finite box.  This
module keeps that regularization and the actual closed-channel support separate.
No divided second-index matrix is evaluated at the old top.
-/
namespace JonesRec.Holonomic.LowerSymmetryFutureSource811
open QSeries QSeries.RacahNewton
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def futureEdgeWeight (v : K) (n k : ℕ) : K :=
  (-1)^k*qfac v (n+1-k)/((qfac v k)^2*qfac v (n+k+1))

theorem future_edge_in_box (v : K) (n k : ℕ) (hk : k ≤ n) :
    futureEdgeWeight v n k =
      qn v ((n : ℤ)+1-k)*NewtonSource811.edgeWeight v n k := by
  unfold futureEdgeWeight NewtonSource811.edgeWeight
  rw [show n+1-k=(n-k)+1 by omega,qfac_succ]
  rw [show ((n-k : ℕ) : ℤ)+1=(n : ℤ)+1-k by omega]
  ring

theorem future_edge_at_top (v : K) (n : ℕ) :
    futureEdgeWeight v n (n+1)=NewtonSource811.edgeWeight v n (n+1) := by
  simp [futureEdgeWeight,NewtonSource811.edgeWeight]

theorem future_edge_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    futureEdgeWeight v n (n+1) ≠ 0 := by
  have hf (m : ℕ) : qfac v m ≠ 0 :=
    qfac_ne_zero (quantum_generic v m) m le_rfl
  unfold futureEdgeWeight
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hf _)
  · exact mul_ne_zero (pow_ne_zero _ (hf _)) (hf _)

def edgeFreeState (v : K) (n k1 k2 k3 : ℕ)
    (c : WeightedChannelState811.Coordinate) : K :=
  (TwistedSource811.scale v n*NewtonSource811.edgeWeight v n k1*
    NewtonSource811.edgeWeight v n k3)*ChannelState811.tensor v n k1 k2 k3 c

theorem actual_state_factor (v : K) (n k1 k2 k3 : ℕ)
    (c : WeightedChannelState811.Coordinate) :
    WeightedChannelState811.state v n k1 k2 k3 c =
      NewtonSource811.edgeWeight v n k2*edgeFreeState v n k1 k2 k3 c := by
  unfold WeightedChannelState811.state WeightedChannelState811.scalar edgeFreeState
  ring

def edgeFreeVolume (v : K) (n k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) : K :=
  ∑ k1 ∈ Finset.range (n+1),
    ThirdEndpointSource811.originalShape v (v^n) ((v^k1)^2) i*
      edgeFreeState v n k1 k2 k3
        (Boundary13State811.coordinate (ThirdEndpointSource811.originalIncident i) t)

def edgeFreeBirth (v : K) (n k2 k3 : ℕ) (t : Fin 4) : K :=
  TwistedSource811.scale v n*RankFourPrimitive811.bornWeight v n*
    NewtonSource811.edgeWeight v n k3*
    TwistedChannel.term true v 0 (n+1)*NegativeFace811.leafTerm v k2 (n+1)*
      LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t)

def edgeFreeSource44 (v : K) (n k2 k3 : ℕ) (it : Fin 11 × Fin 4) : K :=
  if h : it.1.val < 10 then edgeFreeVolume v n k2 k3 ⟨it.1.val,h⟩ it.2
  else edgeFreeBirth v n k2 k3 it.2

def serializedEdgeFree44 (v : K) (n k2 k3 : ℕ) (c : Fin 44) : K :=
  edgeFreeSource44 v n k2 k3 (finProdFinEquiv.symm c)

theorem actual_volume_factor (v : K) (n k2 k3 : ℕ) (i : Fin 10) (t : Fin 4) :
    ThirdEndpointSource811.source44Volume v n k2 k3 i t =
      NewtonSource811.edgeWeight v n k2*edgeFreeVolume v n k2 k3 i t := by
  unfold ThirdEndpointSource811.source44Volume edgeFreeVolume
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k1 _
  rw [actual_state_factor]
  ring

theorem actual_birth_factor (v : K) (n k2 k3 : ℕ) (t : Fin 4) :
    RankFourPrimitive811.birth1 v n k2 k3 (Boundary13State811.tailBits t) =
      NewtonSource811.edgeWeight v n k2*edgeFreeBirth v n k2 k3 t := by
  unfold RankFourPrimitive811.birth1 edgeFreeBirth
  ring

theorem actual_source_factor (v : K) (n k2 k3 : ℕ) (it : Fin 11 × Fin 4) :
    ThirdEndpointSource811.source44 v n k2 k3 it =
      NewtonSource811.edgeWeight v n k2*edgeFreeSource44 v n k2 k3 it := by
  unfold ThirdEndpointSource811.source44 edgeFreeSource44
  split_ifs
  · exact actual_volume_factor v n k2 k3 _ _
  · exact actual_birth_factor v n k2 k3 _

theorem actual_serialized_factor (v : K) (n k2 k3 : ℕ) (c : Fin 44) :
    ThirdEndpointSource811.serializedSource44 v n k2 k3 c =
      NewtonSource811.edgeWeight v n k2*serializedEdgeFree44 v n k2 k3 c :=
  actual_source_factor v n k2 k3 _

theorem future_tensor_closed (v : K) (n k1 k3 : ℕ)
    (c : WeightedChannelState811.Coordinate) (hc : c 1=0 ∨ c 2=0) :
    ChannelState811.tensor v n k1 (n+1) k3 c=0 := by
  have hn := TwoIndexChannel.source_support_right false v n k1 (n+1) (by omega)
  have hp := TwoIndexChannel.source_support true v n (n+1) k3 (by omega)
  unfold ChannelState811.tensor ChannelTensorState.tensorState ChannelState811.vertices
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  rcases hc with hc | hc
  · simp [hc,ChannelState811.vec,TwoIndexChannel.state,hn]
  · simp [hc,ChannelState811.vec,TwoIndexChannel.state,hp]

theorem future_state_closed (v : K) (n k1 k3 : ℕ)
    (c : WeightedChannelState811.Coordinate) (hc : c 1=0 ∨ c 2=0) :
    edgeFreeState v n k1 (n+1) k3 c=0 := by
  unfold edgeFreeState
  rw [future_tensor_closed v n k1 k3 c hc,mul_zero]

theorem future_volume_closed (v : K) (n k3 : ℕ) (i : Fin 10) (t : Fin 4)
    (hc : (Boundary13State811.incident (ThirdEndpointSource811.originalIncident i)).2=0 ∨
      (Boundary13State811.tailBits t).1=0) :
    edgeFreeVolume v n (n+1) k3 i t=0 := by
  unfold edgeFreeVolume
  apply Finset.sum_eq_zero
  intro k1 _
  rw [future_state_closed v n k1 k3 _ (by
    simpa [Boundary13State811.coordinate] using hc),mul_zero]

/-- The four minimal original symmetry primitives select these actual future
coordinates after cancellation; the finite channel support kills each one. -/
theorem minimal_future_coordinates (v : K) (n k3 : ℕ) :
    serializedEdgeFree44 v n (n+1) k3 12=0 ∧
    serializedEdgeFree44 v n (n+1) k3 13=0 ∧
    serializedEdgeFree44 v n (n+1) k3 32=0 ∧
    serializedEdgeFree44 v n (n+1) k3 33=0 := by
  have hz (i : Fin 10) (t : Fin 4)
      (hc : (Boundary13State811.incident (ThirdEndpointSource811.originalIncident i)).2=0 ∨
        (Boundary13State811.tailBits t).1=0) := future_volume_closed v n k3 i t hc
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    change edgeFreeVolume v n (n+1) k3 _ _=0
    apply hz
    right
    rfl

/-- Every surviving future coordinate in the twelve empty-upper rows. -/
def futureClosedColumn : Fin 14 → Fin 44 := ![2,3,6,7,12,13,18,19,22,23,26,27,32,33]

theorem actual_future_closed_columns (v : K) (n k3 : ℕ) (i : Fin 14) :
    serializedEdgeFree44 v n (n+1) k3 (futureClosedColumn i)=0 := by
  fin_cases i
  all_goals
    change edgeFreeVolume v n (n+1) k3 _ _=0
    apply future_volume_closed
    first | left; rfl | right; rfl

def regularizedGauge (v : K) (n k : ℕ) : K := -(v-v⁻¹)*v^(n+k+1)

private theorem quantum_future_factor (v N V : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0) (hd : v-v⁻¹ ≠ 0) :
    V^2-v^2*N^2 = -(v-v⁻¹)*(v*N*V)*Q v (v*N/V) := by
  have hq : (v-v⁻¹)*Q v (v*N/V) = v*N/V-(v*N/V)⁻¹ := by
    unfold Q
    rw [mul_comm (v-v⁻¹),div_mul_cancel₀ _ hd]
  symm
  calc
    -(v-v⁻¹)*(v*N*V)*Q v (v*N/V) = -(v*N*V)*((v-v⁻¹)*Q v (v*N/V)) := by ring
    _ = -(v*N*V)*(v*N/V-(v*N/V)⁻¹) := by rw [hq]
    _ = V^2-v^2*N^2 := by field_simp [hv,hN,hV]; ring

theorem actual_future_factor (v : K) [Ore.QGeneric v] (n k : ℕ) :
    (v^k)^2-v^2*(v^n)^2=
      regularizedGauge v n k*qn v ((n : ℤ)+1-k) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v-v⁻¹ ≠ 0 := by
    intro hz
    have hh := quantum_generic v 1 1 (by omega) (by omega)
    simp [qn,hz] at hh
  rw [show (n : ℤ)+1-k=(n : ℤ)-k+1 by ring,
    TwistedChannel.qn_difference_nat v hv n k 1]
  simp only [zpow_one]
  unfold regularizedGauge
  rw [show v^(n+k+1)=v*(v^n)*(v^k) by simp [pow_add,pow_succ]; ring]
  exact quantum_future_factor v (v^n) (v^k) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd

theorem actual_edge_regularization (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    ((v^k)^2-v^2*(v^n)^2)*NewtonSource811.edgeWeight v n k=
      regularizedGauge v n k*futureEdgeWeight v n k := by
  rw [actual_future_factor,future_edge_in_box v n k hk]
  ring

theorem future_gauge_binding (v : K) [Ore.QGeneric v] (n : ℕ) :
    regularizedGauge v n (n+1)=(1-v^2)*v*(v^n)^2 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold regularizedGauge
  simp only [pow_add,pow_succ]
  field_simp [hv]
  ring

theorem future_gauge_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    regularizedGauge v n (n+1) ≠ 0 := by
  rw [future_gauge_binding]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact sub_ne_zero.mpr (Ne.symm (Ore.QGeneric.pow_ne_one (q := v) 2 (by omega)))
    · exact Ore.QGeneric.ne_zero
  · exact pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)

def regularizedSource44 (v : K) (n k2 k3 : ℕ) (c : Fin 44) : K :=
  regularizedGauge v n k2*futureEdgeWeight v n k2*serializedEdgeFree44 v n k2 k3 c

theorem actual_regularized_source (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2 ≤ n) (c : Fin 44) :
    ((v^k2)^2-v^2*(v^n)^2)*ThirdEndpointSource811.serializedSource44 v n k2 k3 c=
      regularizedSource44 v n k2 k3 c := by
  rw [actual_serialized_factor]
  unfold regularizedSource44
  rw [← mul_assoc,actual_edge_regularization v n k2 hk]

theorem actual_regularized_future_closed (v : K) (n k3 : ℕ) (i : Fin 14) :
    regularizedSource44 v n (n+1) k3 (futureClosedColumn i)=0 := by
  unfold regularizedSource44
  rw [actual_future_closed_columns v n k3 i,mul_zero]

#print axioms future_edge_in_box
#print axioms future_edge_at_top
#print axioms future_edge_ne
#print axioms actual_state_factor
#print axioms actual_volume_factor
#print axioms actual_birth_factor
#print axioms actual_source_factor
#print axioms actual_serialized_factor
#print axioms future_tensor_closed
#print axioms future_state_closed
#print axioms future_volume_closed
#print axioms minimal_future_coordinates
#print axioms actual_future_closed_columns
#print axioms actual_future_factor
#print axioms actual_edge_regularization
#print axioms future_gauge_binding
#print axioms future_gauge_ne
#print axioms actual_regularized_source
#print axioms actual_regularized_future_closed
end
end JonesRec.Holonomic.LowerSymmetryFutureSource811
