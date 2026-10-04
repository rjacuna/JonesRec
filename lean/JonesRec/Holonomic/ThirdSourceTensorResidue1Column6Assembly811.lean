import JonesRec.Holonomic.ThirdSourceTensorResidue1Column6Bindings811
import JonesRec.Holonomic.ThirdSourceTensorResidue1MiddleSupport811
namespace JonesRec.Holonomic.ThirdSourceTensorResidue1Column6Assembly811
open ThirdSourceTensorResidue1Recipe811 ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem combined_aux (v N Y Z : K) (a : Fin 20→K) (b : Fin 4→K) (c : Fin 3→K) :
    (∑ i, a i*coreSelected v N Y (selectedRows i) 6) +
    (∑ i, b i*coreWeight 0 v N Y Z (linearRows i) 6) +
    (∑ i, c i*coreWeight 1 v N Y Z (zeroRows i) 6) =
    a 8*coreSelected v N Y 11 6+a 15*coreSelected v N Y 32 6+a 18*coreSelected v N Y 49 6+
    b 2*coreWeight 0 v N Y Z 6 6+c 0*coreWeight 1 v N Y Z 2 6 := by
  simp_rw [ThirdSourceTensorResidue1MiddleSupport811.selected6 v N Y Z,
    ThirdSourceTensorResidue1MiddleSupport811.linear6 v N Y Z,
    ThirdSourceTensorResidue1MiddleSupport811.zero6 v N Y Z,mul_ite,mul_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [Fin.succ,Fin.ext_iff,add_assoc]
  rfl

theorem actual_combined (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k3<n) : combined v (v^n) ((v^k2)^2) ((v^k3)^2) 6=0 := by
  unfold combined
  rw [combined_aux,ThirdSourceTensorResidue1Column6Bindings811.selected11,
    ThirdSourceTensorResidue1Column6Bindings811.selected32,ThirdSourceTensorResidue1Column6Bindings811.selected49,
    ThirdSourceTensorResidue1Column6Bindings811.linear6,ThirdSourceTensorResidue1Column6Bindings811.zero2]
  exact ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C6.ActualCoefficient.actual_coefficient v hv n k2 k3 hk
#print axioms combined_aux
#print axioms actual_combined
end
end JonesRec.Holonomic.ThirdSourceTensorResidue1Column6Assembly811
