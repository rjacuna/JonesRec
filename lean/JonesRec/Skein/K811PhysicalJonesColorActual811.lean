import JonesRec.Skein.K811PhysicalColorRowActual174
import JonesRec.Holonomic.PhysicalJonesColorAssembly811
namespace JonesRec.Skein.K811PhysicalJonesColorActual811
open Holonomic.PhysicalJonesColorAssembly811 Holonomic.PhysicalSecondScalarAssembly811
open Holonomic.ThirdCoupledSource811 Holonomic.ThirdEndpointSource811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The immutable first color row, with the genuine new third face and original
signed diagonal; every summation retains its literal finite range. -/
def literalReadout (v : K) (n : ℕ) : K :=
  (∑ k3 ∈ Finset.range (n+1),
    dotProduct
      (fun j => Recon.RationalCircuit.eval ![v,v^n,(v^k3)^2]
        (K811PhysicalOffset1Literals.originalInput j))
      (actualCoupled174 v n k3)) +
  (∑ k2 ∈ Finset.range (n+1),
    dotProduct (Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k2)
      (born3Source v n k2)) +
  dotProduct (Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n)
    (born3Source v n n)
theorem literal_readout_binding (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n : ℕ) :
    originalReadout v n
      (fun k3 => K811PhysicalColorRowLiterals.literalQuotient130 v (v^n) ((v^k3)^2))
      (fun k3 k => Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow
        v (v^n) ((v^k)^2) ((v^k3)^2))
      (fun k3 => Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12
        v (v^n) ((v^k3)^2)) = literalReadout v n := by
  unfold originalReadout literalReadout
  apply congrArg (fun x : K => x +
    (∑ k2 ∈ Finset.range (n+1),
      dotProduct (Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k2)
        (born3Source v n k2)) +
    dotProduct (Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n)
      (born3Source v n n))
  apply Finset.sum_congr rfl
  intro k3 hk3
  have h3 : k3≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hk3)
  simpa only [pow_zero,one_pow] using
    congrArg (fun r : Fin 174 → K => dotProduct r (actualCoupled174 v n k3))
      (K811PhysicalColorRowLiterals.actual_color_row_literals v hv n k3 h3)
/-- An actual all-index next-color identity, with no local scalar, terminal,
source-vanishing or annihilation assumption. -/
theorem actual_next_jones_literal (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1) =
      literalReadout Holonomic.PhysicalSecondScalarAssembly811.formalV n := by
  letI := Holonomic.TerminalFirstFormalSource811.parameter_generic
  have hv := Holonomic.TerminalFirstFormalSource811.parameter_transcendental
  have h := actual_next_jones_original n
    (fun k3 => K811PhysicalColorRowLiterals.literalQuotient130
      Holonomic.PhysicalSecondScalarAssembly811.formalV (Holonomic.PhysicalSecondScalarAssembly811.formalV^n)
      ((Holonomic.PhysicalSecondScalarAssembly811.formalV^k3)^2))
    (fun k3 k => Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow
      Holonomic.PhysicalSecondScalarAssembly811.formalV (Holonomic.PhysicalSecondScalarAssembly811.formalV^n)
      ((Holonomic.PhysicalSecondScalarAssembly811.formalV^k)^2)
      ((Holonomic.PhysicalSecondScalarAssembly811.formalV^k3)^2))
    (fun k3 => Holonomic.PhysicalSecondPrimitiveTopCoefficients811.canonicalTop12
      Holonomic.PhysicalSecondScalarAssembly811.formalV (Holonomic.PhysicalSecondScalarAssembly811.formalV^n)
      ((Holonomic.PhysicalSecondScalarAssembly811.formalV^k3)^2))
    (fun k3 _ => K811PhysicalInteriorActual44.actual_interior44 _ hv n k3)
    (fun k3 h3 => K811PhysicalTerminalActual12.actual_terminal12 _ hv n k3 h3)
  exact h.trans (literal_readout_binding _ hv n)
#print axioms literal_readout_binding
#print axioms actual_next_jones_literal
end
end JonesRec.Skein.K811PhysicalJonesColorActual811
