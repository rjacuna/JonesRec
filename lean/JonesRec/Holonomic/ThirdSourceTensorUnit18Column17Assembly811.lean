import JonesRec.Holonomic.ThirdSourceTensorUnit18Column17Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column17Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column17Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column17Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem combined_column17 (v N Y Z : K) : combined v N Y Z 17 =
    linearWeights v N Z 3*coreWeight 0 v N Y Z 17 17 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 17 +
    zeroWeights v N Z 5*coreWeight 1 v N Y Z 11 17 +
    zeroWeights v N Z 8*coreWeight 1 v N Y Z 17 17 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact ThirdSourceTensorUnit17Column17Assembly811.combined_column17_aux v N Y Z _ _
#print axioms combined_column17
theorem actual_column17_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 17=0 := by
  rw [combined_column17,
    ThirdSourceTensorUnit18Column17Recipe811.linear17 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column17Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column17Recipe811.zero11 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column17Recipe811.zero17 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C17.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column17_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column17Assembly811
