import JonesRec.Holonomic.PhysicalSecondCreated811
import JonesRec.Holonomic.BornPhysicalLiteral811
import JonesRec.Holonomic.ThirdEndpointRational811
import JonesRec.Holonomic.BornDiagonalPhysical811

/-! The actual newly created third face, with both other index boxes complete.
This uses the next-color source, not an old-color endpoint substitution. -/
namespace JonesRec.Holonomic.PhysicalThirdCreated811
open ThirdEndpointSource811 ThirdEndpointTail811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_created_first_box (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2 ≤ n+1) :
    (∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 0 := by
  have hp := PhysicalSecondCreated811.physical_source_readout v (n+1) k2 (n+1)
  have he := actual_source_component v (n+1) k2 h2 (0,0)
  change serializedSource44 v (n+1) k2 (n+1) 0 = _ at hp
  change serializedSource44 v (n+1) k2 (n+1) 0 = _ at he
  exact hp.symm.trans he

/-- The true created third face includes the new second-index corner. -/
theorem actual_created_face (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    ∑ k2 ∈ Finset.range (n+2),
      weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 0 := by
  apply Finset.sum_congr rfl
  intro k2 hk2
  exact actual_created_first_box v n k2 (by have h := Finset.mem_range.mp hk2; omega)

/-- The original endpoint fraction times the original born color row. -/
def oldColorRow (v : K) (n k : ℕ) (i : Fin 11) : K :=
  ThirdEndpointRational811.tailFraction v (v^(n+1)) ((v^k)^2) 0 *
    BornPhysicalLiteral811.originalRow v (v^n) ((v^k)^2) i

theorem actual_old_color_readout (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k ≤ n) :
    weightedTail v (n+1) k 0 * born3Source v (n+1) k 0 =
      dotProduct (oldColorRow v n k) (born3Source v n k) := by
  rw [BornPhysicalLiteral811.actual_source_row v n k hk,
    ThirdEndpointRational811.original_tail_at]
  simp only [dotProduct, oldColorRow, Finset.mul_sum, mul_assoc]

/-- The old second-index box is transported by the original born color row;
the genuine new corner remains explicit for diagonal transport. -/
theorem actual_created_face_old_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    (∑ k ∈ Finset.range (n+1), dotProduct (oldColorRow v n k) (born3Source v n k)) +
      weightedTail v (n+1) (n+1) 0 * born3Source v (n+1) (n+1) 0 := by
  rw [actual_created_face, show n+2=(n+1)+1 by omega, Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_old_color_readout v n k (by have h := Finset.mem_range.mp hk; omega)

/-- Actual old-color diagonal row, retaining the next-color endpoint weight. -/
def cornerRow (v : K) (n : ℕ) (i : Fin 11) : K :=
  ThirdEndpointRational811.tailFraction v (v^(n+1)) ((v^(n+1))^2) 0 *
    BornDiagonalPhysical811.diagonalRow v n i

theorem actual_corner_readout (v : K) [Ore.QGeneric v] (n : ℕ) :
    weightedTail v (n+1) (n+1) 0 * born3Source v (n+1) (n+1) 0 =
      dotProduct (cornerRow v n) (born3Source v n n) := by
  rw [BornDiagonalPhysical811.actual_diagonal_row,
    ThirdEndpointRational811.original_tail_at]
  simp only [dotProduct, cornerRow, Finset.mul_sum, mul_assoc]

/-- Complete physical created-third face in old-color sources, including
its genuine new second-index corner. No source transition is assumed. -/
theorem actual_created_face_reduced (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    (∑ k ∈ Finset.range (n+1), dotProduct (oldColorRow v n k) (born3Source v n k)) +
      dotProduct (cornerRow v n) (born3Source v n n) := by
  rw [actual_created_face_old_color, actual_corner_readout]

#print axioms actual_corner_readout
#print axioms actual_created_face_reduced
#print axioms actual_old_color_readout
#print axioms actual_created_face_old_color
#print axioms actual_created_first_box
#print axioms actual_created_face
end
end JonesRec.Holonomic.PhysicalThirdCreated811
