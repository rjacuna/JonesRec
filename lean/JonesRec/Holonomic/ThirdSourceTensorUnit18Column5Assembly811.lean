import JonesRec.Holonomic.ThirdSourceTensorUnit18Column5Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column5Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column5Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column5Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

omit [Algebra ℚ K] in
theorem combined_column5 (v N Y Z : K) : combined v N Y Z 5 =
    linearWeights v N Z 0*coreWeight 0 v N Y Z 5 5 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 5 +
    zeroWeights v N Z 1*coreWeight 1 v N Y Z 3 5 +
    zeroWeights v N Z 2*coreWeight 1 v N Y Z 5 5 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact ThirdSourceTensorUnit17Column5Assembly811.combined_column5_aux v N Y Z _ _

theorem actual_column5_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 5 = 0 := by
  rw [combined_column5,ThirdSourceTensorUnit18Column5Recipe811.linear5 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column5Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column5Recipe811.zero3 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column5Recipe811.zero5 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column5_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column5Assembly811
