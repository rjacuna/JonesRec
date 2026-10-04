import JonesRec.Holonomic.ThirdSourceTensorUnit18Column21Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column21Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column21Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column21Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem combined_column21 (v N Y Z : K) : combined v N Y Z 21 =
    linearWeights v N Z 5*coreWeight 0 v N Y Z 21 21 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 21 +
    zeroWeights v N Z 10*coreWeight 1 v N Y Z 21 21 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact ThirdSourceTensorUnit17Column21Assembly811.combined_column21_aux v N Y Z _ _
#print axioms combined_column21
theorem actual_column21_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 21=0 := by
  rw [combined_column21,
    ThirdSourceTensorUnit18Column21Recipe811.linear21 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column21Recipe811.zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column21Recipe811.zero21 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C21.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column21_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column21Assembly811
