import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.TopBindings
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.WeightBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.ActualCoefficient
open Fractions ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def coefficient (v N Z Y : K) (i : Fin 4) : K := a v N Z Y i / b v N Z Y i

theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreWeight 0 v (v^n) ((v^k2)^2) ((v^k3)^2) 5 5 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 1 5 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 3 5 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 5 5 = 0 := by
  have h := fraction_identity v n k2 k3 hk
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hY := pow_ne_zero 2 (pow_ne_zero k2 (Ore.QGeneric.ne_zero (q:=v)))
  norm_num only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ] at h
  erw [TopBindings.fraction_weight055 _ _ _ _ ho hm hY,
    WeightBindings.fraction_weight15 _ _ _ _ ho hm hY,
    WeightBindings.fraction_weight35 _ _ _ _ ho hm hY,
    TopBindings.fraction_weight155 _ _ _ _ ho hm hY] at h
  unfold coefficient
  linear_combination (norm := ring_nf!) h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.ActualCoefficient
