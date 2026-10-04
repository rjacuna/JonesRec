import JonesRec.Holonomic.PhysicalThirdCreated811
import JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedBoxAt811
import JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedTop811

namespace JonesRec.Holonomic.PhysicalThirdCreatedBindings811
open PhysicalThirdCreated811
noncomputable section
variable {K : Type*} [Field K]

/-- The stored interior coordinate-zero circuit is the actual old-color row
coefficient, rather than merely an identity between unbound fractions. -/
theorem saved_old_zero [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    Recon.RationalCircuit.eval
      (PhysicalReductionOffset1BornCreatedBox811.xs v (v^n) (v^(2*k)))
      PhysicalReductionOffset1BornInteriorCoordinate0.node13 = oldColorRow v n k 0 := by
  rw [PhysicalReductionOffset1BornCreatedBoxAt811.actual_created_box_product_at v hv n k hk]
  simp only [oldColorRow, BornPhysicalLiteral811.originalRow]
  congr 2 <;> simp [pow_succ, pow_mul, mul_comm]

/-- The same saved coefficient supplies all four repeated first classes. -/
theorem saved_old_zero_class [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) (i : Fin 11)
    (hi : i=0 ∨ i=2 ∨ i=4 ∨ i=7) :
    Recon.RationalCircuit.eval
      (PhysicalReductionOffset1BornCreatedBox811.xs v (v^n) (v^(2*k)))
      PhysicalReductionOffset1BornInteriorCoordinate0.node13 = oldColorRow v n k i := by
  rw [saved_old_zero v hv n k hk]
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

/-- The two omitted original born-row coordinates are identically zero. -/
theorem old_row_zero_coordinates (v : K) (n k : ℕ) (i : Fin 11)
    (hi : i=6 ∨ i=9) : oldColorRow v n k i = 0 := by
  rcases hi with rfl | rfl <;>
    simp [oldColorRow, BornPhysicalLiteral811.originalRow]

/-- The stored created-top circuit supplies the actual corner weight. -/
theorem saved_corner_weight (v : K) [Ore.QGeneric v] (n : ℕ) (Y : K) :
    ThirdEndpointTail811.weightedTail v (n+1) (n+1) 0 =
      Recon.RationalCircuit.eval
        (PhysicalReductionOffset1BornCreatedTop811.xs v (v^n) Y)
        PhysicalReductionOffset1BornUpperCoordinate0.node1 := by
  have h := PhysicalReductionOffset1BornCreatedTop811.actual_created_endpoint v n Y
  exact h

/-- The physical diagonal term consumes the stored top coefficient. -/
theorem actual_saved_corner (v : K) [Ore.QGeneric v] (n : ℕ) (Y : K) :
    ThirdEndpointTail811.weightedTail v (n+1) (n+1) 0 *
      ThirdEndpointSource811.born3Source v (n+1) (n+1) 0 =
    Recon.RationalCircuit.eval
      (PhysicalReductionOffset1BornCreatedTop811.xs v (v^n) Y)
      PhysicalReductionOffset1BornUpperCoordinate0.node1 *
      dotProduct (BornDiagonalPhysical811.diagonalRow v n)
        (ThirdEndpointSource811.born3Source v n n) := by
  rw [saved_corner_weight v n Y, BornDiagonalPhysical811.actual_diagonal_row]

#print axioms saved_old_zero_class
#print axioms old_row_zero_coordinates
#print axioms saved_old_zero
#print axioms saved_corner_weight
#print axioms actual_saved_corner
end
end JonesRec.Holonomic.PhysicalThirdCreatedBindings811
