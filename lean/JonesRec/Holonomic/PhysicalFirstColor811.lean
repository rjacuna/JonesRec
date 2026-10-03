import JonesRec.Holonomic.FirstAxisColorOne811
import JonesRec.Holonomic.ThirdEndpointSource811

/-! The physical color readout integrated over the old first-index box.
This is an identity of actual channel sums, not a coefficient-table or guard
theorem. The newly created first-index face is deliberately separate. -/
namespace JonesRec.Holonomic.PhysicalFirstColor811
open FirstAxisColorOne811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def firstCoefficients (v N : K) : Fin 10 → K :=
  ![c0 v N,c1 v N,c0 v N,c1 v N,c0 v N,c1 v N,0,c0 v N,c1 v N,0]

private theorem tensor_readout (s : Fin 4 → Fin 2 → K) (w : K) :
    (∑ c : Fin 4 → Fin 2, w * ChannelTensorState.tensorState s c) =
      ∑ t : Fin 4, w * (
        ChannelTensorState.tensorState s ![0,0,(Boundary13State811.tailBits t).1,
          (Boundary13State811.tailBits t).2] +
        ChannelTensorState.tensorState s ![0,1,(Boundary13State811.tailBits t).1,
          (Boundary13State811.tailBits t).2] +
        ChannelTensorState.tensorState s ![1,0,(Boundary13State811.tailBits t).1,
          (Boundary13State811.tailBits t).2] +
        ChannelTensorState.tensorState s ![1,1,(Boundary13State811.tailBits t).1,
          (Boundary13State811.tailBits t).2]) := by
  classical
  have hp := Finset.prod_univ_sum (fun _ : Fin 4 => (Finset.univ : Finset (Fin 2))) s
  simp only [Fintype.piFinset_univ] at hp
  rw [← Finset.mul_sum]
  change w * (∑ c : Fin 4 → Fin 2, ∏ i, s i (c i)) = _
  rw [← hp]
  simp [ChannelTensorState.tensorState, Boundary13State811.tailBits,
    Fin.prod_univ_succ, Fin.sum_univ_succ]
  ring

theorem actual_first_readout (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) :
    (c0 v (v^n)+c1 v (v^n)/((v^k1)^2-pole v (v^n))) *
      (∑ c, WeightedChannelState811.state v n k1 k2 k3 c) =
      ∑ i : Fin 10, ∑ t : Fin 4,
        firstCoefficients v (v^n) i * originalShape v (v^n) ((v^k1)^2) i *
          WeightedChannelState811.state v n k1 k2 k3
            (Boundary13State811.coordinate (originalIncident i) t) := by
  simp_rw [original_shape_binding v n k1]
  simp only [WeightedChannelState811.state, ChannelState811.tensor]
  rw [tensor_readout]
  simp [firstCoefficients, Boundary13State811.shape, originalIncident,
    Boundary13State811.coordinate, Boundary13State811.incident,
    Boundary13State811.tailBits, ChannelTensorState.tensorState,
    Fin.sum_univ_succ, Fin.prod_univ_succ, pole, div_eq_mul_inv]
  ring

/-- The old box contribution to the first integrated physical color row.
The k1=n+1 term is not discarded or identified with this old box. -/
theorem actual_old_first_box (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k1 ∈ Finset.range (n+1), TwistedSource811.scale v (n+1) *
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
        ∑ i : Fin 10, ∑ t : Fin 4,
          firstCoefficients v (v^n) i * source44Volume v n k2 k3 i t := by
  have hpoint (k1 : ℕ) (hk : k1 ∈ Finset.range (n+1)) :
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3 =
        remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
          ∑ i : Fin 10, ∑ t : Fin 4,
            firstCoefficients v (v^n) i * originalShape v (v^n) ((v^k1)^2) i *
              WeightedChannelState811.state v n k1 k2 k3
                (Boundary13State811.coordinate (originalIncident i) t) := by
    rw [actual_source_reduction v n k1 k2 k3 (by simpa using hk) h2 h3]
    rw [mul_assoc, actual_first_readout]
  rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [source44Volume, Finset.mul_sum, mul_assoc]

/-- Complete first-index color box, with the genuinely created term retained
as its actual channel value. Further elimination must bind this face rather
than silently treating the old-box identity as full color transport. -/
theorem actual_first_box (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k1 ∈ Finset.range (n+2), TwistedSource811.scale v (n+1) *
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
        (∑ i : Fin 10, ∑ t : Fin 4,
          firstCoefficients v (v^n) i * source44Volume v n k2 k3 i t) +
      TwistedSource811.scale v (n+1) * ChannelNetwork811.term v (n+1) (n+1) k2 k3 := by
  rw [show n+2 = (n+1)+1 by omega, Finset.sum_range_succ,
    actual_old_first_box v n k2 k3 h2 h3]

#print axioms actual_first_readout
#print axioms actual_old_first_box
#print axioms actual_first_box
end
end JonesRec.Holonomic.PhysicalFirstColor811
