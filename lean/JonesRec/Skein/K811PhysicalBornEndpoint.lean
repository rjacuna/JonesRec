import JonesRec.Skein.K811PhysicalBornOldBox
import JonesRec.Holonomic.PhysicalBornColorDecomposition811

/-! Bind the retained created endpoint to the already proved original signed
diagonal readout, and the finite Born box to the actual coupled source. -/
namespace JonesRec.Skein.K811PhysicalBornEndpoint
open Holonomic Holonomic.ThirdEndpointSource811 Holonomic.ThirdCoupledSource811
open K811PhysicalBornOldBox
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_next_color_readout (v : K) [Ore.QGeneric v] (n : ℕ) :
    nextColorReadout v n = actualCoupled174 v (n+1) (n+1) 0 := by
  rw [PhysicalBornColorDecomposition811.actual_born_physical_sum]
  simp only [nextColorReadout, pow_succ, mul_comm v]

variable [Algebra ℚ K]

/-- The original signed diagonal row acts on the actual old terminal Born
source. Its source law is independently proved from the defining channels. -/
theorem actual_created_endpoint (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n : ℕ) :
    createdEndpoint v n =
      dotProduct (PhysicalBornColorDecomposition811.originalDiagonalRow v n)
        (born3Source v n n) := by
  unfold createdEndpoint PhysicalBornColorDecomposition811.originalDiagonalRow
  rw [BornDiagonalLiteral811.actual_source_row v hv n, smul_dotProduct]
  simp only [smul_eq_mul, pow_succ, mul_comm v]

theorem actual_next_born_original (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n : ℕ) :
    actualCoupled174 v (n+1) (n+1) 0 = oldBoxContribution v n +
      dotProduct (PhysicalBornColorDecomposition811.originalDiagonalRow v n)
        (born3Source v n n) := by
  rw [← actual_next_color_readout v n, actual_next_color_box,
    actual_created_endpoint v hv n]

#print axioms actual_next_color_readout
#print axioms actual_created_endpoint
#print axioms actual_next_born_original

end
end JonesRec.Skein.K811PhysicalBornEndpoint
