import JonesRec.Holonomic.ThirdSourceTensorUnit18Column19Recipe811
import JonesRec.Holonomic.ThirdSourceTensorUnit17Column19Assembly811
namespace JonesRec.Holonomic.ThirdSourceTensorUnit18Column19Assembly811
open ThirdSourceTensorUnit18Recipe811 ThirdSourceTensorUnit17Support811
open ThirdSourceTensorUnit17Column19Support811 ThirdSourceTensorCanonicalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
theorem combined_column19 (v N Y Z : K) : combined v N Y Z 19 =
    linearWeights v N Z 4*coreWeight 0 v N Y Z 19 19 +
    zeroWeights v N Z 0*coreWeight 1 v N Y Z 1 19 +
    zeroWeights v N Z 4*coreWeight 1 v N Y Z 9 19 +
    zeroWeights v N Z 6*coreWeight 1 v N Y Z 13 19 +
    zeroWeights v N Z 9*coreWeight 1 v N Y Z 19 19 := by
  unfold combined
  simp_rw [selected_zero,mul_zero,Finset.sum_const_zero,zero_add]
  exact ThirdSourceTensorUnit17Column19Assembly811.combined_column19_aux v N Y Z _ _
#print axioms combined_column19
theorem actual_column19_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    combined v (v^n) ((v^k2)^2) ((v^k3)^2) 19=0 := by
  rw [combined_column19,
    ThirdSourceTensorUnit18Column19Recipe811.linear19 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column19Recipe811.zero1 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column19Recipe811.zero9 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column19Recipe811.zero13 v (v^n) ((v^k3)^2) ((v^k2)^2),
    ThirdSourceTensorUnit18Column19Recipe811.zero19 v (v^n) ((v^k3)^2) ((v^k2)^2)]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C19.ActualCoefficient.actual_coefficient v n k2 k3 hk
#print axioms actual_column19_at
end
end JonesRec.Holonomic.ThirdSourceTensorUnit18Column19Assembly811
