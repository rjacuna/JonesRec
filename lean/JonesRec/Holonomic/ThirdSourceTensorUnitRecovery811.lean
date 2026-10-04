import JonesRec.Holonomic.ThirdSourceTensorUnit17Coupled811
import JonesRec.Holonomic.ThirdSourceTensorUnit18Coupled811
import JonesRec.Holonomic.ThirdSourceTensorUnitGuard811
namespace JonesRec.Holonomic.ThirdSourceTensorUnitRecovery811
open ThirdSourceTensorCoreFinite811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false

def recovered17Row (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
  (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2))⁻¹ •
    ThirdSourceTensorUnit17Coupled811.unitRow v n k3 e

def recovered18Row (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
  (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2))⁻¹ •
    ThirdSourceTensorUnit18Coupled811.unitRow v n k3 e

theorem actual_recovered17 (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    dotProduct (recovered17Row v n k3 e) (actualCoupled174 v n k3) =
      ∑ k2 ∈ Finset.range (n+1), sourceSlice v n k2 k3 e 1 := by
  rw [recovered17Row,smul_dotProduct,smul_eq_mul,
    ThirdSourceTensorUnit17Coupled811.actual_unit_row v hv n k3 hk e,
    ← mul_assoc,inv_mul_cancel₀ (ThirdSourceTensorUnitGuard811.b0_ne_at v n k3 hk),one_mul]

theorem actual_recovered18 (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    dotProduct (recovered18Row v n k3 e) (actualCoupled174 v n k3) =
      ∑ k2 ∈ Finset.range (n+1), sourceSlice v n k2 k3 e 3 := by
  rw [recovered18Row,smul_dotProduct,smul_eq_mul,
    ThirdSourceTensorUnit18Coupled811.actual_unit_row v hv n k3 hk e,
    ← mul_assoc,inv_mul_cancel₀ (ThirdSourceTensorUnitGuard811.b0_ne_at v n k3 hk),one_mul]
#print axioms actual_recovered17
#print axioms actual_recovered18
end
end JonesRec.Holonomic.ThirdSourceTensorUnitRecovery811
