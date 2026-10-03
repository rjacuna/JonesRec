import JonesRec.Holonomic.PhysicalReductionOffset1BornUpperCoordinate0
import JonesRec.Holonomic.BornDiagonalLiteral811

namespace JonesRec.Holonomic.PhysicalReductionOffset1BornDiagonalEntry811
noncomputable section
variable {K : Type*} [Field K]

theorem original_D00_binding (v N Y : K) :
    Recon.RationalCircuit.eval ![v,N,Y] PhysicalReductionOffset1BornUpperCoordinate0.node2 =
      BornDiagonalLiteral811.originalRow v N 0 := by
  simp [PhysicalReductionOffset1BornUpperCoordinate0.node2,Recon.RationalCircuit.eval,
    BornDiagonalLiteral811.originalRow,BornDiagonalLiteral811.value0,
    BornDiagonalLiteral811.numerator0,BornDiagonalLiteral811.denominator0,
    BornDiagonalLiteral811.rawnumerator0,BornDiagonalLiteral811.rawdenominator0,div_eq_mul_inv]
  congr 1 <;> ring
#print axioms original_D00_binding
end
end JonesRec.Holonomic.PhysicalReductionOffset1BornDiagonalEntry811
