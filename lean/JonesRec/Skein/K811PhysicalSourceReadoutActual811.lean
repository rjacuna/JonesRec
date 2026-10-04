import JonesRec.Skein.K811PhysicalJonesColorActual811
import JonesRec.Skein.K811PhysicalOffset1SerializedReadout
namespace JonesRec.Skein.K811PhysicalSourceReadoutActual811
open Holonomic.ActualMomentSource811
open K811PhysicalJonesColorActual811 K811PhysicalOffset1SerializedReadout
open K811PhysicalOffset1LiteralSourceClasses
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- The genuine outer new-face contribution, including its original signed
corner. Neither term is dropped or identified with zero. -/
def bornReadout (n : ℕ) : Scalar :=
  (∑ k2 ∈ Finset.range (n+1),
    dotProduct (Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k2)
      (Holonomic.ThirdEndpointSource811.born3Source v n k2)) +
  dotProduct (Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n)
    (Holonomic.ThirdEndpointSource811.born3Source v n n)
theorem actual_old_box_sum (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+1),
      dotProduct
        (fun j => Recon.RationalCircuit.eval ![v,v^n,(v^k3)^2]
          (K811PhysicalOffset1Literals.originalInput j))
        (Holonomic.ThirdCoupledSource811.actualCoupled174 v n k3)) =
      ∑ j : Fin 174, oldContribution v n j := by
  unfold dotProduct
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  unfold oldContribution
  apply Finset.sum_congr rfl
  intro k hk
  simp only [← pow_mul,Nat.mul_comm]
/-- Actual row0 reduction into the unchanged1319 source layout. Profiles are
arbitrary because this row has zero frame/future coefficients. -/
theorem actual_old_box_serialized (frame future : Profile) (n : ℕ) :
    (∑ k3 ∈ Finset.range (n+1),
      dotProduct
        (fun j => Recon.RationalCircuit.eval ![v,v^n,(v^k3)^2]
          (K811PhysicalOffset1Literals.originalInput j))
        (Holonomic.ThirdCoupledSource811.actualCoupled174 v n k3)) =
      dotProduct (serializedRow n) (source1319 frame future n) :=
  (actual_old_box_sum n).trans (actual_serialized_readout frame future n).symm
/-- Exact physical color1 readout with true finite faces still explicit. -/
theorem actual_next_jones_serialized (frame future : Profile) (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1) =
      dotProduct (serializedRow n) (source1319 frame future n) + bornReadout n := by
  have h := actual_next_jones_literal n
  change Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1) =
    literalReadout v n at h
  refine h.trans ?_
  unfold literalReadout bornReadout
  exact (congrArg (fun x : Scalar => x +
    (∑ k2 ∈ Finset.range (n+1),
      dotProduct (Holonomic.PhysicalBornColorDecomposition811.oldBornRow v n k2)
        (Holonomic.ThirdEndpointSource811.born3Source v n k2)) +
    dotProduct (Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n)
      (Holonomic.ThirdEndpointSource811.born3Source v n n))
    (actual_old_box_serialized frame future n)).trans (add_assoc _ _ _)
#print axioms actual_old_box_sum
#print axioms actual_old_box_serialized
#print axioms actual_next_jones_serialized
end
end JonesRec.Skein.K811PhysicalSourceReadoutActual811
