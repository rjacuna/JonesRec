import JonesRec.Holonomic.PhysicalReductionOffset1BornOriginalGuards811
import JonesRec.Holonomic.PhysicalReductionOffset1BornInteriorCoordinate0
import JonesRec.Holonomic.PhysicalReductionOffset1BornLowerCoordinate0
import JonesRec.Holonomic.PhysicalReductionOffset1BornUpperCoordinate0
namespace JonesRec.Holonomic.PhysicalReductionOffset1BornRegular811
open PhysicalReductionOffset1BornOriginalGuards811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem interior_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.Regular ![v,v^n,v^(2*k)] PhysicalReductionOffset1BornInteriorCoordinate0.output := by
  have hd3 := interiorDenominator3_ne_at v hv n k
  have hd4 := interiorDenominator4_ne_at v hv n k
  have hd7 := interiorDenominator7_ne_at v hv n k
  have hd8 := interiorDenominator8_ne_at v hv n k
  have hd13 := interiorDenominator13_ne_at v hv n k
  have hd14 := interiorDenominator14_ne_at v hv n k
  simp_all [PhysicalReductionOffset1BornInteriorCoordinate0.output,PhysicalReductionOffset1BornInteriorCoordinate0.node3,PhysicalReductionOffset1BornInteriorCoordinate0.node4,PhysicalReductionOffset1BornInteriorCoordinate0.node5,PhysicalReductionOffset1BornInteriorCoordinate0.node7,PhysicalReductionOffset1BornInteriorCoordinate0.node8,PhysicalReductionOffset1BornInteriorCoordinate0.node9,PhysicalReductionOffset1BornInteriorCoordinate0.node12,PhysicalReductionOffset1BornInteriorCoordinate0.node13,PhysicalReductionOffset1BornInteriorCoordinate0.node14,PhysicalReductionOffset1BornInteriorCoordinate0.node15,PhysicalReductionOffset1BornInteriorCoordinate0.node16,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,interiorDenominator3,interiorDenominator4,interiorDenominator7,interiorDenominator8,interiorDenominator13,interiorDenominator14]
#print axioms interior_regular_at
theorem lower_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.Regular ![v,v^n,v^(2*k)] PhysicalReductionOffset1BornLowerCoordinate0.output := by
  have hd0 := lowerDenominator0_ne_at v hv n k
  simp_all [PhysicalReductionOffset1BornLowerCoordinate0.output,PhysicalReductionOffset1BornLowerCoordinate0.node0,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,lowerDenominator0]
#print axioms lower_regular_at
theorem upper_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.Regular ![v,v^n,v^(2*k)] PhysicalReductionOffset1BornUpperCoordinate0.output := by
  have hd1 := upperDenominator1_ne_at v hv n k
  have hd2 := upperDenominator2_ne_at v hv n k
  have hd5 := upperDenominator5_ne_at v hv n k
  have hd6 := upperDenominator6_ne_at v hv n k
  simp_all [PhysicalReductionOffset1BornUpperCoordinate0.output,PhysicalReductionOffset1BornUpperCoordinate0.node1,PhysicalReductionOffset1BornUpperCoordinate0.node2,PhysicalReductionOffset1BornUpperCoordinate0.node3,PhysicalReductionOffset1BornUpperCoordinate0.node5,PhysicalReductionOffset1BornUpperCoordinate0.node6,PhysicalReductionOffset1BornUpperCoordinate0.node7,PhysicalReductionOffset1BornUpperCoordinate0.node8,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,upperDenominator1,upperDenominator2,upperDenominator5,upperDenominator6]
#print axioms upper_regular_at
/-- Exact pilot arithmetic on its original regular domain at every index.
Actual created-box and transport aliases remain separate obligations. -/
theorem interior_output_zero_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] PhysicalReductionOffset1BornInteriorCoordinate0.output = 0 :=
  PhysicalReductionOffset1BornInteriorCoordinate0.rational_output_zero _ (interior_regular_at v hv n k)
#print axioms interior_output_zero_at
theorem lower_output_zero_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] PhysicalReductionOffset1BornLowerCoordinate0.output = 0 :=
  PhysicalReductionOffset1BornLowerCoordinate0.rational_output_zero _ (lower_regular_at v hv n k)
#print axioms lower_output_zero_at
theorem upper_output_zero_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] PhysicalReductionOffset1BornUpperCoordinate0.output = 0 :=
  PhysicalReductionOffset1BornUpperCoordinate0.rational_output_zero _ (upper_regular_at v hv n k)
#print axioms upper_output_zero_at
end
end JonesRec.Holonomic.PhysicalReductionOffset1BornRegular811
