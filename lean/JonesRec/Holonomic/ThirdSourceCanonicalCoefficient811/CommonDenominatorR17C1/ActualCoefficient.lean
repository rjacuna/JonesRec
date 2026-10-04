import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.SelectedBindings
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.TargetBinding
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight1Binding
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.Weight3Binding
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.ActualCoefficient
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811 ThirdSourceTensorNodeAffine811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def coefficient (v N Z Y : K) (i : Fin 5) : K := a v N Z Y i / b v N Z Y i

/-- One original source column of the missing unit relation. This is a
coefficient identity, not the full 22-column relation or annihilation. -/
theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreSelected v (v^n) ((v^k2)^2) 28 1 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreSelected v (v^n) ((v^k2)^2) 44 1 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 1 1 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 3 1 =
    b0 v (v^n) ((v^k3)^2) := by
  have h := fraction_identity v n k2 k3 hk
  have hi := ThirdSourceIndex811.regular_at v n k2 k3 hk
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  norm_num only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ] at h
  erw [SelectedBindings.selected28,SelectedBindings.selected44,
    Weight1Binding.fraction_binding _ _ _ _ hi.v_ne hi.N_ne hi.x2_ne hi.quantum hm.self hm.mixed,
    Weight3Binding.fraction_binding _ _ _ _ hi.v_ne hi.N_ne hi.x2_ne hi.quantum hm.self hm.mixed,
    TargetBinding.negative_target _ _ _ _ ho] at h
  unfold coefficient
  linear_combination (norm := ring_nf!) h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.ActualCoefficient
