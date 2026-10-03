import JonesRec.Skein.K811PhysicalBornEndpoint
import JonesRec.Holonomic.PhysicalReductionOffset1BornRegular811
import JonesRec.Holonomic.PhysicalReductionOffset1BornCreatedTop811
import JonesRec.Holonomic.PhysicalReductionOffset1BornDiagonalEntry811

/-! The saved upper reduction coefficient-zero is the original signed
diagonal coefficient acting on the actual old terminal Born source. -/
namespace JonesRec.Skein.K811PhysicalBornUpperCoefficient0
open Holonomic
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem actual_upper_coefficient_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)]
      PhysicalReductionOffset1BornUpperCoordinate0.node5 =
      PhysicalBornColorDecomposition811.originalDiagonalRow v n 0 := by
  have hz := PhysicalReductionOffset1BornRegular811.upper_output_zero_at v hv n k
  simp only [PhysicalReductionOffset1BornUpperCoordinate0.output,
    PhysicalReductionOffset1BornUpperCoordinate0.node8,
    PhysicalReductionOffset1BornUpperCoordinate0.node7,
    PhysicalReductionOffset1BornUpperCoordinate0.node6,
    PhysicalReductionOffset1BornUpperCoordinate0.node3,
    Recon.RationalCircuit.eval, inv_one] at hz
  have he : Recon.RationalCircuit.eval ![v,v^n,v^(2*k)]
      PhysicalReductionOffset1BornUpperCoordinate0.node5 =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)]
        PhysicalReductionOffset1BornUpperCoordinate0.node1 *
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)]
        PhysicalReductionOffset1BornUpperCoordinate0.node2 := by
    linear_combination hz
  rw [PhysicalReductionOffset1BornDiagonalEntry811.original_D00_binding] at he
  rw [show Recon.RationalCircuit.eval ![v,v^n,v^(2*k)]
      PhysicalReductionOffset1BornUpperCoordinate0.node1 =
      ThirdEndpointRational811.tailFraction v (v*(v^n)) (v^2*(v^n)^2) 0 from
    PhysicalReductionOffset1BornCreatedTop811.original_created_tail v (v^n) (v^(2*k))] at he
  rw [he]
  unfold PhysicalBornColorDecomposition811.originalDiagonalRow
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 2 <;> simp [pow_succ] <;> ring

#print axioms actual_upper_coefficient_at
end
end JonesRec.Skein.K811PhysicalBornUpperCoefficient0
