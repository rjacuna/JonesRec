import JonesRec.Skein.K811Color2MovingPoleThirdEndpoint811

/-! The genuine new third face for the moving-pole contribution. The pole
is precisely original retained coordinate1 at the new color, so no new
source family or numerical certificate is needed for this face binding. -/
namespace JonesRec.Skein.K811Color2MovingPoleThirdCreated811
open QSeries Holonomic Holonomic.ThirdEndpointSource811 Holonomic.ThirdEndpointTail811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

/-- Retained coordinate1 carries the physical first-index moving pole. -/
theorem actual_pole_source (v : K) [Ore.QGeneric v] (m k2 k3 : ℕ) :
    (∑ k1 ∈ Finset.range (m+1),
      (TwistedSource811.scale v m * ChannelNetwork811.term v m k1 k2 k3) /
        ((v^k1)^2-1/(v^4*(v^m)^2))) = source44 v m k2 k3 (1,0) := by
  change _ = source44Volume v m k2 k3 1 0
  unfold source44Volume
  apply Finset.sum_congr rfl
  intro k1 _
  rw [original_shape_binding]
  simp [originalIncident, Boundary13State811.shape, Boundary13State811.coordinate,
    Boundary13State811.incident, Boundary13State811.tailBits,
    WeightedChannelState811.state, WeightedChannelState811.scalar,
    ChannelState811.tensor, ChannelTensorState.tensorState, ChannelState811.vertices,
    ChannelState811.vec, TwoIndexChannel.state, TwistedChannel.state,
    ChannelNetwork811.term, Fin.prod_univ_succ, div_eq_mul_inv]
  <;> ring

/-- The new third face is born coordinate1, with the full first-index box. -/
theorem actual_created_first_box (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2 ≤ n+1) :
    (∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) /
        ((v^k1)^2-1/(v^6*(v^n)^2))) =
      weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 1 := by
  have hp := actual_pole_source v (n+1) k2 (n+1)
  have he := actual_source_component v (n+1) k2 h2 (1,0)
  have hv : v^4*(v^(n+1))^2 = v^6*(v^n)^2 := by rw [pow_succ]; ring
  rw [hv] at hp
  exact hp.trans he

/-- The complete created third face retains the new second-index corner. -/
theorem actual_created_face (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) /
        ((v^k1)^2-1/(v^6*(v^n)^2))) =
      (∑ k2 ∈ Finset.range (n+1),
        weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 1) +
      weightedTail v (n+1) (n+1) 0 * born3Source v (n+1) (n+1) 1 := by
  have h : (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) /
        ((v^k1)^2-1/(v^6*(v^n)^2))) =
      ∑ k2 ∈ Finset.range (n+2),
        weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 1 := by
    apply Finset.sum_congr rfl
    intro k hk
    exact actual_created_first_box v n k (by have h := Finset.mem_range.mp hk; omega)
  rw [h, show n+2=(n+1)+1 by omega, Finset.sum_range_succ]

#print axioms actual_pole_source
#print axioms actual_created_first_box
#print axioms actual_created_face
end
end JonesRec.Skein.K811Color2MovingPoleThirdCreated811
