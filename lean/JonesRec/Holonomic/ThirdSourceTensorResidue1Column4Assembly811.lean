import JonesRec.Holonomic.ThirdSourceTensorResidue1Column4Bindings811
import JonesRec.Holonomic.ThirdSourceTensorResidue1MiddleSupport811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Column4Assembly811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem combined_aux (v N Y Z : K) (a : Fin 20→K) (b : Fin 4→K) (c : Fin 3→K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 4) +
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) 4) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 4) =
    a 6*coreSelected v N Y 9 4+a 14*coreSelected v N Y 31 4+a 16*coreSelected v N Y 47 4+
    b 0*coreWeight 0 v N Y Z 4 4+c 0*coreWeight 1 v N Y Z 2 4 := by
  simp_rw [ThirdSourceTensorResidue1MiddleSupport811.selected4 v N Y Z,
    ThirdSourceTensorResidue1MiddleSupport811.linear4 v N Y Z,
    ThirdSourceTensorResidue1MiddleSupport811.zero4 v N Y Z,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  rfl

theorem actual_combined (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k3<n) : combined v (v^n) ((v^k2)^2) ((v^k3)^2) 4=0 := by
  unfold combined
  rw [combined_aux,ThirdSourceTensorResidue1Column4Bindings811.selected9,
    ThirdSourceTensorResidue1Column4Bindings811.selected31,ThirdSourceTensorResidue1Column4Bindings811.selected47,
    ThirdSourceTensorResidue1Column4Bindings811.linear4,ThirdSourceTensorResidue1Column4Bindings811.zero2]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C4.ActualCoefficient.actual_coefficient v hv n k2 k3 hk
#print axioms combined_aux
#print axioms actual_combined
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Column4Assembly811
