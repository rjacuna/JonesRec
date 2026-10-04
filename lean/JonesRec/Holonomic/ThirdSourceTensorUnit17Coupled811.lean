import JonesRec.Holonomic.ThirdSourceTensorUnit17Finite811
import JonesRec.Holonomic.ThirdSourceTensorSelectedMomentSource811
import JonesRec.Holonomic.ThirdSourceTensorBoundarySource811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit17Coupled811
open ThirdSourceTensorUnit17Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorCoreFinite811 ThirdSourceTensorBoundarySource811
open ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Actual selected and endpoint readouts for the complete unit18 recipe. -/
theorem actual_coupled_readout (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    (∑ i, selectedWeights v (v^n) ((v^k3)^2) i *
      actualCoupled174 v n k3 ((finProdFinEquiv (selectedRows i,e)).castAdd 44)) +
    (∑ i, linearWeights v (v^n) ((v^k3)^2) i *
      dotProduct (boundaryRow 0 v n k3 (linearRows i) e) (actualCoupled174 v n k3)) +
    (∑ i, zeroWeights v (v^n) ((v^k3)^2) i *
      dotProduct (boundaryRow 1 v n k3 (zeroRows i) e) (actualCoupled174 v n k3)) =
    ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) *
      (∑ k2 ∈ Finset.range (n+1), sourceSlice v n k2 k3 e 1) := by
  have h := ThirdSourceTensorUnit17Finite811.actual_finite v n k3 hk e
  change (∑ i, selectedWeights v (v^n) ((v^k3)^2) i *
    ThirdSourceTensorTopFamilyFinite811.selectedMoment v n k3 e (selectedRows i)) +
    (∑ i, linearWeights v (v^n) ((v^k3)^2) i *
    ThirdSourceTensorTopFamilyFinite811.primitiveBoundary 0 v n k3 e (linearRows i)) +
    (∑ i, zeroWeights v (v^n) ((v^k3)^2) i *
    ThirdSourceTensorTopFamilyFinite811.primitiveBoundary 1 v n k3 e (zeroRows i)) = _ at h
  simpa only [ThirdSourceTensorSelectedMomentSource811.actual_coupled_moment,
    actual_boundary_readout 0 v hv n k3 (Nat.le_of_lt hk),
    actual_boundary_readout 1 v hv n k3 (Nat.le_of_lt hk)] using h

def unitRow (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
  (∑ i, selectedWeights v (v^n) ((v^k3)^2) i •
    Pi.single ((finProdFinEquiv (selectedRows i,e)).castAdd 44) (1:K)) +
  (∑ i, linearWeights v (v^n) ((v^k3)^2) i •
    boundaryRow 0 v n k3 (linearRows i) e) +
  (∑ i, zeroWeights v (v^n) ((v^k3)^2) i •
    boundaryRow 1 v n k3 (zeroRows i) e)

theorem actual_unit_row (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    dotProduct (unitRow v n k3 e) (actualCoupled174 v n k3) =
    ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2) *
      (∑ k2 ∈ Finset.range (n+1), sourceSlice v n k2 k3 e 1) := by
  classical
  simpa only [unitRow,add_dotProduct,sum_dotProduct,smul_dotProduct,
    smul_eq_mul,single_dotProduct,one_mul] using actual_coupled_readout v hv n k3 hk e
#print axioms actual_unit_row

#print axioms actual_coupled_readout
end
end JonesRec.Holonomic.ThirdSourceTensorUnit17Coupled811
