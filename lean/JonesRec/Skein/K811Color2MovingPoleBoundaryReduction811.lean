import JonesRec.Skein.K811Color2MovingPoleBox811

/-! Reduction of the moving-pole boundary data to old-color summands and
the original first-created child. The corner is the same weighted prefix
as the second face, so it introduces no independent new-color source. -/
namespace JonesRec.Skein.K811Color2MovingPoleBoundaryReduction811
open QSeries Holonomic Holonomic.ThirdEndpointSource811 Holonomic.ThirdEndpointTail811
open Holonomic.PhysicalSecondCreatedPrefix811 K811Color2MovingPoleBox811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def poleDenominator (v : K) (n k : ℕ) : K :=
  (v^k)^2-1/(v^6*(v^n)^2)

/-- The retained pole has no lattice singularity, including either endpoint. -/
theorem pole_ne (v : K) [Ore.QGeneric v] (n k : ℕ) :
    poleDenominator v n k ≠ 0 := by
  unfold poleDenominator
  rw [show (v^k)^2 = v^(2*k) by rw [← pow_mul, Nat.mul_comm]]
  exact ChannelPoleRegularity.negative_denominator_ne v n k 3 (by omega)

/-- Complete weighted prefix reduced to old-color channel factors and the
proved first-created child; no new-color prefix is left on the right. -/
theorem actual_old_prefix (v : K) [Ore.QGeneric v] (n : ℕ) :
    qfac v (2*n+1)*weightedPrefix v n =
      (∑ k ∈ Finset.range (n+1),
        ((constantCoefficient v (v^n)+mixedCoefficient v (v^n)*
          originalShape v (v^n) ((v^k)^2) 1)/poleDenominator v n k)*
        NewtonSource811.edgeWeight v n k*
        (TwistedChannel.source true v n k+TwistedChannel.term true v k (n+1))*
        TwoIndexChannel.source false v n k n) +
      TerminalFirstState811.firstChild v n /
        (qn v (2*(n : ℤ)+3)*poleDenominator v n (n+1)) := by
  unfold weightedPrefix
  rw [show n+2=(n+1)+1 by omega, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [← mul_div_assoc, actual_old_prefix_point v n k
      (by have h := Finset.mem_range.mp hk; omega)]
    unfold poleDenominator
    ring
  · rw [← mul_div_assoc, actual_created_first, div_div]
    rfl

/-- The new third-face corner is exactly the second-face prefix at k3=n+1. -/
theorem actual_corner (v : K) [Ore.QGeneric v] (n : ℕ) :
    weightedTail v (n+1) (n+1) 0 * born3Source v (n+1) (n+1) 1 =
      secondFace v n (n+1) := by
  exact (K811Color2MovingPoleThirdCreated811.actual_created_first_box
    v n (n+1) le_rfl).symm.trans (actual_second_face v n (n+1))

/-- Full physical box with the new-color corner eliminated. -/
theorem actual_complete_box (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+2), ∑ k2 ∈ Finset.range (n+2),
      ∑ k1 ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3) /
        poleDenominator v n k1) =
    (∑ k3 ∈ Finset.range (n+1),
      ((∑ k2 ∈ Finset.range (n+1), oldReadout v n k2 k3) + secondFace v n k3)) +
    ((∑ k2 ∈ Finset.range (n+1),
      weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 1) +
      secondFace v n (n+1)) := by
  unfold poleDenominator
  rw [K811Color2MovingPoleBox811.actual_complete_box, actual_corner]

#print axioms pole_ne
#print axioms actual_old_prefix
#print axioms actual_corner
#print axioms actual_complete_box
end
end JonesRec.Skein.K811Color2MovingPoleBoundaryReduction811
