import JonesRec.Holonomic.ThirdSourceTensorUnit18Column7Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column7Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column7Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column7Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

omit [Algebra ℚ K] in
theorem combined_column7 (v N Y Z : K) : combined v N Y Z 7 =
    linearWeights v N Z 1*coreWeight 0 v N Y Z 7 7 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 7 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 7 +
    zeroWeights v N Z 3*coreWeight 1 v N Y Z 7 7 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact ThirdSourceTensorUnit17Column7Assembly811.combined_column7_aux v N Y Z _ _

theorem actual_column7_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 7 = 0 := by
  rw [combined_column7,ThirdSourceTensorUnit18Column7Recipe811.linear7 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column7Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column7Recipe811.zero3 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column7Recipe811.zero7 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column7_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column7Assembly811
