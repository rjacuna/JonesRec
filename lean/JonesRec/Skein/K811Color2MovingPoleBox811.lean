import JonesRec.Skein.K811Color2MovingPoleThirdCreated811
import JonesRec.Holonomic.PhysicalSecondCreated811

/-! Complete finite-box decomposition of the physical moving-pole source.
The remaining reductions are explicit: old source44/lower8, one weighted
prefix and the new-color born coordinate1, including its diagonal corner. -/
namespace JonesRec.Skein.K811Color2MovingPoleBox811
open Holonomic Holonomic.ThirdEndpointSource811 Holonomic.ThirdEndpointTail811
open K811Color2MovingPoleSourceRow811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def weightedPrefix (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+2),
    PhysicalSecondCreatedPrefix811.prefixSummand v n k /
      ((v^k)^2-1/(v^6*(v^n)^2))

def secondFace (v : K) (n k3 : ℕ) : K :=
  PhysicalSecondCreated811.createdOutside v n k3 *
    QSeries.TwistedChannel.source false v (n+1) k3 * weightedPrefix v n

/-- The true new second face, without dropping the first-index pole. -/
theorem actual_second_face (v : K) [Ore.QGeneric v] (n k3 : ℕ) :
    (∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 (n+1) k3) /
        ((v^k1)^2-1/(v^6*(v^n)^2))) = secondFace v n k3 := by
  simp_rw [PhysicalSecondCreated811.actual_created_point]
  unfold secondFace weightedPrefix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

def oldReadout (v : K) (n k2 k3 : ℕ) : K :=
  dotProduct (sourceRow44 v n k2 k3) (source44 v n k2 k3) +
    dotProduct (lowerRow8 v n k2 k3) (lowerSource8 v n k2 k3)

/-- All three complete ranges, with the first-created face included in the
old readout, and the second/third-created faces counted exactly once. -/
theorem actual_complete_box (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2), ∑ k2 ∈ Finset.range (n+2),
      ∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3) /
        ((v^k1)^2-1/(v^6*(v^n)^2))) =
    (∑ k3 ∈ Finset.range (n+1),
      ((∑ k2 ∈ Finset.range (n+1), oldReadout v n k2 k3) + secondFace v n k3)) +
    ((∑ k2 ∈ Finset.range (n+1),
      weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 1) +
      weightedTail v (n+1) (n+1) 0 * born3Source v (n+1) (n+1) 1) := by
  conv_lhs => rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
  rw [K811Color2MovingPoleThirdCreated811.actual_created_face]
  congr 1
  apply Finset.sum_congr rfl
  intro k3 hk3
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ, actual_second_face]
  congr 1
  apply Finset.sum_congr rfl
  intro k2 hk2
  exact actual_complete_first_readout v n k2 k3
    (by have h := Finset.mem_range.mp hk2; omega)
    (by have h := Finset.mem_range.mp hk3; omega)

#print axioms actual_second_face
#print axioms actual_complete_box
end
end JonesRec.Skein.K811Color2MovingPoleBox811
