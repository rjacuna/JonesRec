import JonesRec.Holonomic.ThirdSourceTensorTopFamilyFinite811
import JonesRec.Holonomic.ThirdCoupledSource811

/-! The selected moments in the finite residue identities are coordinates
of the original actual coupled source, not new abstract source variables. -/
namespace JonesRec.Holonomic.ThirdSourceTensorSelectedMomentSource811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorTopFamilyFinite811 ThirdSourceMoments811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

theorem actual_selected_contraction (v N Y : K) (r : Fin 65) (e : Fin 2)
    (f : Fin 44 → K) :
    (selectedMatrix130 v N Y).mulVec f (finProdFinEquiv (r,e)) =
      dotProduct (coreSelected v N Y r) (fun s => f (finProdFinEquiv (s,e))) := by
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44)]
  simp only [Fintype.sum_prod_type, actual_selected_pair]
  apply Finset.sum_congr rfl
  intro s hs
  simp

theorem actual_selected_moment (v : K) (n k3 : ℕ) (e : Fin 2) (r : Fin 65) :
    selectedMoment v n k3 e r =
      actualQuotient130 v n k3 (finProdFinEquiv (r,e)) := by
  unfold selectedMoment actualQuotient130
  simp only [Finset.sum_apply, actual_selected_contraction]
  rfl

theorem actual_coupled_moment (v : K) (n k3 : ℕ) (e : Fin 2) (r : Fin 65) :
    selectedMoment v n k3 e r =
      actualCoupled174 v n k3 ((finProdFinEquiv (r,e)).castAdd 44) := by
  rw [actual_selected_moment]
  simp [actualCoupled174]

#print axioms actual_selected_contraction
#print axioms actual_selected_moment
#print axioms actual_coupled_moment
end
end JonesRec.Holonomic.ThirdSourceTensorSelectedMomentSource811
