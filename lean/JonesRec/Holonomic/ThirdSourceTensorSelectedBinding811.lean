import JonesRec.Holonomic.ThirdSourceMoments811
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Actual selected B130 is the immutable65-row core tensor the two-state identity.
The finite selector lemma is checked against the original130-row table. -/
namespace JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
open ThirdSourceMoments811
open scoped Kronecker
noncomputable section
variable {K : Type*} [Field K]

def originalKeep65 : Fin 65 → Fin 88 := ![0,2,8,10,12,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,50,52,53,54,55,56,57,58,60,62,64,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]
def coreCoordinates (r : Fin 65) : Fin 4 × Fin 22 :=
  finProdFinEquiv.symm (originalKeep65 r)
def coreSelected (v N Y : K) : Matrix (Fin 65) (Fin 22) K :=
  fun r c => if c=(coreCoordinates r).2 then
    literalShape v N Y (coreCoordinates r).1 else 0

theorem actual_selector_pair (i : Fin 65) (e : Fin 2) :
    momentCoordinates (finProdFinEquiv (i,e)) =
      ((coreCoordinates i).1,finProdFinEquiv ((coreCoordinates i).2,e)) := by
  set_option maxRecDepth 4096 in
    fin_cases i <;> fin_cases e <;> decide

theorem actual_selected_pair (v N Y : K) (i : Fin 65) (j : Fin 22) (e f : Fin 2) :
    selectedMatrix130 v N Y (finProdFinEquiv (i,e)) (finProdFinEquiv (j,f)) =
      coreSelected v N Y i j * (if e=f then 1 else 0) := by
  rw [selectedMatrix130,actual_selector_pair]
  simp only [coreSelected,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases hc : j=(coreCoordinates i).2 <;> by_cases he : e=f <;>
    simp [hc,he,eq_comm]

theorem actual_selected_kronecker (v N Y : K) :
    Matrix.reindex (finProdFinEquiv : Fin 65 × Fin 2 ≃ Fin 130).symm
      (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44).symm (selectedMatrix130 v N Y) =
        coreSelected v N Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext ⟨i,e⟩ ⟨j,f⟩
  simpa only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.kronecker_apply,Matrix.one_apply] using
    actual_selected_pair v N Y i j e f
#print axioms actual_selected_kronecker
end
end JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
