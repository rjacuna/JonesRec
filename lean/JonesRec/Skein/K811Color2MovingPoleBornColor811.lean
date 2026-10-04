import JonesRec.Skein.K811Color2MovingPoleBoundaryReduction811

/-! Actual color reduction for the born moving-pole coordinate. Its right
side contains only old-color channel states and the existing created child.
Compression of the weighted old summands into the fixed moments is separate. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornColor811
open QSeries Holonomic Holonomic.BirthStratumPrimitive811 Holonomic.ThirdEndpointSource811 Holonomic.ThirdEndpointTail811
open Holonomic.BornPhysicalColor811 K811Color2MovingPoleBoundaryReduction811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem physical_pole_readout (v : K) [Ore.QGeneric v] (m k2 : ℕ) :
    born3Source v m k2 1 = born3Outside v m k2 *
      ∑ k ∈ Finset.range (m+1),
        (NewtonSource811.edgeWeight v m k*TwistedChannel.source true v m k*
          TwoIndexChannel.source false v m k k2)/((v^k)^2-1/(v^4*(v^m)^2)) := by
  change born3Volume v m k2 1 = _
  unfold born3Volume
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [original_shape_binding]
  simp [originalIncident,Boundary13State811.shape,born3Atom,
    Boundary13State811.incident,ChannelState811.vec,TwistedChannel.state,
    TwoIndexChannel.state,div_eq_mul_inv]
  <;> ring

/-- Explicit weighted old-color summand; the n+1 upper terms are the second
components of the old channel states, not unknown new-color sums. -/
def oldSummand (v : K) (n k k2 : ℕ) : K :=
  born3Outside v n k2 * WeightedChannelState811.edgeColorRatio v n k *
    NewtonSource811.edgeWeight v n k *
    (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1)) *
    (TwoIndexChannel.source false v n k k2+TwoIndexChannel.term false v k k2 (n+1)) /
    poleDenominator v n k

/-- No new-color born source remains after this actual color reduction. -/
theorem actual_born_color (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2≤n) :
    born3Source v (n+1) k2 1 = outsideColorRatio v n k2 *
      ((∑ k ∈ Finset.range (n+1), oldSummand v n k k2) +
        born3Source v n k2 10 /
          (qn v (2*(n : ℤ)+3)*poleDenominator v n (n+1))) := by
  rw [physical_pole_readout,actual_outside_color v n k2 h2]
  have hp : v^4*(v^(n+1))^2 = v^6*(v^n)^2 := by rw [pow_succ]; ring
  simp_rw [hp]
  rw [mul_assoc]
  congr 1
  rw [show n+1+1=n+2 by omega,show n+2=(n+1)+1 by omega,
    Finset.sum_range_succ,mul_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [ChannelNetwork811.edge_color v n k (by simpa using hk),
      TwistedChannel.source_n_succ,TwoIndexChannel.source_n_succ]
    unfold oldSummand poleDenominator WeightedChannelState811.edgeColorRatio
    ring
  · rw [PhysicalFirstBorn811.actual_created_prefix,child_readout]
    unfold BirthStratumPrimitive811.child poleDenominator
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

/-- Boundary readout after actual color reduction, retaining the pole and child. -/
def oldBornReadout (v : K) (n k2 : ℕ) : K :=
  weightedTail v (n+1) k2 0 * outsideColorRatio v n k2 *
    ((∑ k ∈ Finset.range (n+1), oldSummand v n k k2) +
      born3Source v n k2 10 /
        (qn v (2*(n : ℤ)+3)*poleDenominator v n (n+1)))

/-- The complete moving-pole box now contains no next-color born source.
The remaining old-color weighted summands still need fixed-moment reduction. -/
theorem actual_complete_box (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2), ∑ k2 ∈ Finset.range (n+2),
      ∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3) /
        poleDenominator v n k1) =
    (∑ k3 ∈ Finset.range (n+1),
      ((∑ k2 ∈ Finset.range (n+1), K811Color2MovingPoleBox811.oldReadout v n k2 k3) +
        K811Color2MovingPoleBox811.secondFace v n k3)) +
    ((∑ k2 ∈ Finset.range (n+1), oldBornReadout v n k2) +
      K811Color2MovingPoleBox811.secondFace v n (n+1)) := by
  rw [K811Color2MovingPoleBoundaryReduction811.actual_complete_box]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_born_color v n k (by have h := Finset.mem_range.mp hk; omega)]
  exact (mul_assoc _ _ _).symm

/-- This is the actual coupled-source coordinate2 (retained column4),
not a newly introduced source outside the fixed layout. -/
theorem actual_coupled_pole (v : K) [Ore.QGeneric v] (m k3 : ℕ) :
    ThirdCoupledSource811.actualCoupled174 v m k3 2 =
      ∑ k2 ∈ Finset.range (m+1), ∑ k1 ∈ Finset.range (m+1),
        (TwistedSource811.scale v m*ChannelNetwork811.term v m k1 k2 k3) /
          ((v^k1)^2-1/(v^4*(v^m)^2)) := by
  change ThirdCoupledSource811.actualQuotient130 v m k3 2 = _
  simp only [ThirdCoupledSource811.actualQuotient130,Finset.sum_apply,
    ThirdSourceMoments811.selected_matrix_mulVec]
  change (∑ k2 ∈ Finset.range (m+1), (1 / 1 : K)*serializedSource44 v m k2 k3 4) = _
  simp only [div_one,one_mul]
  apply Finset.sum_congr rfl
  intro k2 _
  exact (K811Color2MovingPoleThirdCreated811.actual_pole_source v m k2 k3).symm

/-- Binds the full moving-pole box to the actual next-color source coordinate. -/
theorem actual_coupled_box (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2), ThirdCoupledSource811.actualCoupled174 v (n+1) k3 2) =
      ∑ k3 ∈ Finset.range (n+2), ∑ k2 ∈ Finset.range (n+2),
        ∑ k1 ∈ Finset.range (n+2),
        (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3) /
          poleDenominator v n k1 := by
  simp_rw [actual_coupled_pole]
  have hp : v^4*(v^(n+1))^2 = v^6*(v^n)^2 := by rw [pow_succ]; ring
  simp only [hp,poleDenominator]

#print axioms actual_coupled_pole
#print axioms actual_coupled_box
#print axioms actual_complete_box
#print axioms physical_pole_readout
#print axioms actual_born_color
end
end JonesRec.Skein.K811Color2MovingPoleBornColor811
