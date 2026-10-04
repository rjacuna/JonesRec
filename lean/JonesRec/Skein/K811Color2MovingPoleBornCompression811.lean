import JonesRec.Skein.K811Color2MovingPoleBornColor811
import JonesRec.Holonomic.Born3SecondSource811

namespace JonesRec.Skein.K811Color2MovingPoleBornCompression811
open QSeries Holonomic Holonomic.BirthStratumPrimitive811
open Holonomic.ThirdEndpointSource811 Holonomic.ThirdEndpointTail811
open K811Color2MovingPoleBornColor811 K811Color2MovingPoleRetained811
open K811Color2FirstAxisMovingPoleStateBalance811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Tail3 at the endpoint is a nonzero scalar copy of the born first pair. -/
theorem endpoint_first_states (v : K) [Ore.QGeneric v]
    (n k k2 : ℕ) (h2 : k2≤n) :
    (∑ c : Fin 4, firstState v n k k2 n 3 c) =
      outsideRatio v n * born3Outside v n k2 * NewtonSource811.edgeWeight v n k *
      (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1)) *
      (TwoIndexChannel.source false v n k k2+TwoIndexChannel.term false v k k2 (n+1)) := by
  have hc (c : Fin 4) : firstState v n k k2 n 3 c =
      outsideRatio v n * born3Atom v n k k2 (tailBits c).1 (tailBits c).2 := by
    unfold firstState
    change WeightedChannelState811.state v n k k2 n
      ![(tailBits c).1,(tailBits c).2,(tailBits 3).1,(tailBits 3).2] = _
    simpa [weightedTail,tailRatios] using
      actual_atom v n k k2 h2 (tailBits c).1 (tailBits c).2 3
  simp only [hc]
  simp [Fin.sum_univ_succ,tailBits,born3Atom,ChannelState811.vec,
    TwistedChannel.state,TwoIndexChannel.state]
  <;> ring

theorem old_summand_binding (v : K) [Ore.QGeneric v]
    (n k k2 : ℕ) (h2 : k2≤n) :
    outsideRatio v n * oldSummand v n k k2 =
      v * (K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
        (∑ c : Fin 4, firstState v n k k2 n 3 c)) := by
  have h6 : v^6*(v^n)^2*(v^k)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  rw [endpoint_first_states v n k k2 h2,
    K811Color2MovingPoleIncomingEndpoint811.literal0_alias_regular _ _ _ _
      Ore.QGeneric.ne_zero (pow_ne_zero _ Ore.QGeneric.ne_zero)
      (original_shape_denominators v n k).1 h6]
  unfold oldSummand
  rw [BornPhysicalColor811.edge_color_profile]
  unfold K811Color2MovingPoleBoundaryReduction811.poleDenominator
  ring

/-- The weighted born sum contracts to existing retained11 plus the genuine
old lower source. No sampled identity, new moment or source-zero premise. -/
theorem actual_compression (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2≤n) :
    (∑ k ∈ Finset.range (n+1), oldSummand v n k k2) =
      v * (outsideRatio v n *
        (∑ j : Fin 11, retainedCoefficient v (v^n) ((v^k2)^2) j * born3Source v n k2 j) +
        ∑ r : Fin 2, retainedLowerCoefficient v (v^n) (v^k2) r *
          RankFourPrimitiveBinding811.solverReduced v n k2 n (r,tailBits 3)) /
      outsideRatio v n := by
  have h := K811Color2MovingPoleEndpointState811.actual_finite_balance v n k2 n h2 3
  rw [actual_retained_balance v n k2 n h2 3] at h
  have hr : (∑ j : Fin 11, retainedCoefficient v (v^n) ((v^k2)^2) j * source44 v n k2 n (j,3)) =
      outsideRatio v n * (∑ j : Fin 11,
        retainedCoefficient v (v^n) ((v^k2)^2) j * born3Source v n k2 j) := by
    simp_rw [Born3SecondSource811.actual_endpoint_tail_three v n k2 h2]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hr] at h
  apply (eq_div_iff (Born3SecondSource811.outside_ne_zero v n)).2
  calc
    _ = outsideRatio v n * ∑ k ∈ Finset.range (n+1), oldSummand v n k k2 := mul_comm _ _
    _ = v * ∑ k ∈ Finset.range (n+1),
        K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
          (∑ c : Fin 4, firstState v n k k2 n 3 c) := by
      simp only [Finset.mul_sum,old_summand_binding v n _ k2 h2]
    _ = _ := congrArg (fun x => v*x) h

def compressedBornReadout (v : K) (n k2 : ℕ) : K :=
  weightedTail v (n+1) k2 0 * BornPhysicalColor811.outsideColorRatio v n k2 *
    (v * (outsideRatio v n *
      (∑ j : Fin 11, retainedCoefficient v (v^n) ((v^k2)^2) j * born3Source v n k2 j) +
      ∑ r : Fin 2, retainedLowerCoefficient v (v^n) (v^k2) r *
        RankFourPrimitiveBinding811.solverReduced v n k2 n (r,tailBits 3)) /
      outsideRatio v n + born3Source v n k2 10 /
        (qn v (2*(n : ℤ)+3)*K811Color2MovingPoleBoundaryReduction811.poleDenominator v n (n+1)))

theorem actual_born_readout (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2≤n) :
    oldBornReadout v n k2 = compressedBornReadout v n k2 := by
  unfold oldBornReadout compressedBornReadout
  rw [actual_compression v n k2 h2]

/-- Actual next-color coordinate2 with its born face compressed into existing
old retained and lower sources. The second-index reductions remain explicit. -/
theorem actual_coupled_readout (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2), ThirdCoupledSource811.actualCoupled174 v (n+1) k3 2) =
    (∑ k3 ∈ Finset.range (n+1),
      ((∑ k2 ∈ Finset.range (n+1), K811Color2MovingPoleBox811.oldReadout v n k2 k3) +
        K811Color2MovingPoleBox811.secondFace v n k3)) +
    ((∑ k2 ∈ Finset.range (n+1), compressedBornReadout v n k2) +
      K811Color2MovingPoleBox811.secondFace v n (n+1)) := by
  rw [actual_coupled_box,K811Color2MovingPoleBornColor811.actual_complete_box]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_born_readout v n k (by have h := Finset.mem_range.mp hk; omega)

#print axioms actual_born_readout
#print axioms actual_coupled_readout
#print axioms endpoint_first_states
#print axioms old_summand_binding
#print axioms actual_compression
end
end JonesRec.Skein.K811Color2MovingPoleBornCompression811
