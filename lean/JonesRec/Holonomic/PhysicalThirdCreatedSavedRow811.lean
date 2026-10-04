import JonesRec.Holonomic.PhysicalThirdCreatedActualProducts811
import JonesRec.Holonomic.PhysicalThirdCreatedBindings811
import JonesRec.Holonomic.BornDiagonalLiteral811

namespace JonesRec.Holonomic.PhysicalThirdCreatedSavedRow811
open PhysicalThirdCreated811 PhysicalThirdCreatedBindings811
open PhysicalThirdCreatedActualProducts811 PhysicalThirdCreatedLiteralProducts811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Original combined_created_born_C11_row coordinate order: the repeated
catalog104 circuit, catalog3, two zeros, and catalog105. -/
def savedRow (v N Y : K) (i : Fin 11) : K :=
  match i.val with
  | 0 | 2 | 4 | 7 => Recon.RationalCircuit.eval
      (PhysicalReductionOffset1BornCreatedBox811.xs v N Y)
      PhysicalReductionOffset1BornInteriorCoordinate0.node13
  | 1 | 3 | 5 | 8 => numerator3 v N Y / denominator3 v N Y
  | 10 => numerator105 v N Y / denominator105 v N Y
  | _ => 0

theorem actual_saved_row (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k≤n) :
    savedRow v (v^n) (v^(2*k)) = oldColorRow v n k := by
  have h0 := saved_old_zero v hv n k hk
  have h1 := actual_class1 v hv n k hk
  have h2 := actual_class2 v hv n k hk
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h0
  · exact h1
  · exact h0
  · exact h1
  · simp [savedRow, oldColorRow, BornPhysicalLiteral811.originalRow]
  · exact h0
  · exact h1
  · simp [savedRow, oldColorRow, BornPhysicalLiteral811.originalRow]
  · exact h2

/-- Complete physical created-third face with its saved interior row and
proved physical diagonal row. The diagonal's serialized coefficient binding
is deliberately not assumed. -/
theorem actual_saved_face (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    (∑ k ∈ Finset.range (n+1), dotProduct (savedRow v (v^n) (v^(2*k)))
      (ThirdEndpointSource811.born3Source v n k)) +
      dotProduct (cornerRow v n) (ThirdEndpointSource811.born3Source v n n) := by
  rw [actual_created_face_reduced]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [actual_saved_row v hv n k (by have h := Finset.mem_range.mp hk; omega)]

/-- Original created-top circuit times the already verified original D11 row. -/
def savedDiagonalRow (v N : K) (i : Fin 11) : K :=
  Recon.RationalCircuit.eval (PhysicalReductionOffset1BornCreatedTop811.xs v N 1)
    PhysicalReductionOffset1BornUpperCoordinate0.node1 * BornDiagonalLiteral811.originalRow v N i

theorem actual_saved_diagonal (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n : ℕ) :
    dotProduct (cornerRow v n) (ThirdEndpointSource811.born3Source v n n) =
    dotProduct (savedDiagonalRow v (v^n)) (ThirdEndpointSource811.born3Source v n n) := by
  rw [← actual_corner_readout, BornDiagonalLiteral811.actual_source_row v hv n,
    saved_corner_weight v n 1]
  simp only [savedDiagonalRow, dotProduct, Finset.mul_sum, mul_assoc]

/-- The complete created-third physical face consumes original saved interior
coefficients and the original diagonal transport, including its corner. -/
theorem actual_saved_complete_face (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    (∑ k ∈ Finset.range (n+1), dotProduct (savedRow v (v^n) (v^(2*k)))
      (ThirdEndpointSource811.born3Source v n k)) +
      dotProduct (savedDiagonalRow v (v^n)) (ThirdEndpointSource811.born3Source v n n) := by
  rw [actual_saved_face v hv n, actual_saved_diagonal v hv n]

#print axioms actual_saved_diagonal
#print axioms actual_saved_complete_face
#print axioms actual_saved_row
#print axioms actual_saved_face
end
end JonesRec.Holonomic.PhysicalThirdCreatedSavedRow811
