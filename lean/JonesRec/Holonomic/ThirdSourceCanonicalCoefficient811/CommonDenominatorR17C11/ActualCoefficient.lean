import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.ActualCoefficient
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def coefficient (v N Z Y : K) (i : Fin 4) : K := a v N Z Y i/b v N Z Y i

theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreSelected v (v^n) ((v^k2)^2) 36 11 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreSelected v (v^n) ((v^k2)^2) 54 11 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 1 11 +
    coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 11 11 = 0 := by
  have h := fraction_identity v n k2 k3 hk
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hY := pow_ne_zero 2 (pow_ne_zero k2 (Ore.QGeneric.ne_zero (q:=v)))
  norm_num only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ] at h
  erw [SourceBindings.selected36,SourceBindings.selected54,
    SourceBindings.weight111 _ _ _ _ ho hm hY,
    SourceBindings.weight1111 _ _ _ _ ho hm hY] at h
  unfold coefficient
  linear_combination (norm := ring_nf!) h

theorem independent_inner_index (v N Z Y W : K) (i : Fin 4) :
    coefficient v N Z Y i = coefficient v N Z W i := by
  fin_cases i <;> rfl
#print axioms actual_coefficient
#print axioms independent_inner_index
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C11.ActualCoefficient
