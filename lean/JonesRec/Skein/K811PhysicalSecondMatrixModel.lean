import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
namespace JonesRec.Skein.K811PhysicalSecondMatrixModel
open Holonomic.SecondSourceAssembly811 Holonomic.FirstK2RemainingRows811
open Holonomic.FirstK2RemainingBinding811 Holonomic.FirstK2RemainingSource811
open Holonomic.SecondSourceDirectBinding811 Holonomic.SecondSourceDirectVolume811
open Holonomic.SecondSourceChild811 Holonomic.ThirdSourceIndex811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
/-- The genuine direct source block in squared index variables. -/
def directModel (v N Y Z : K) (i : Fin 8) (t : Fin 4) (jd : Fin 11 × Fin 4) : K :=
  if h : jd.1.val < 10 then originalIncidentMatrix v N Y i ⟨jd.1.val,h⟩*
    tailNodeMatrix (nodeFlat v N Z Y) t jd.2 else 0
/-- Original remaining, direct and created-child blocks, retaining their source channels. -/
def model (v N Y Z : K) (it jd : Fin 11 × Fin 4) : K :=
  ![originalRemaining v N Y Z 0 it.2 (finProdFinEquiv jd),
    directModel v N Y Z 0 it.2 jd,
    directModel v N Y Z 1 it.2 jd,
    directModel v N Y Z 2 it.2 jd,
    originalRemaining v N Y Z 1 it.2 (finProdFinEquiv jd),
    directModel v N Y Z 3 it.2 jd,
    directModel v N Y Z 4 it.2 jd,
    directModel v N Y Z 5 it.2 jd,
    directModel v N Y Z 6 it.2 jd,
    directModel v N Y Z 7 it.2 jd,
    childRow v N Y Z it.2 jd] it.1

theorem actual_source_matrix (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) :
    sourceMatrix v n k2 k3 = model v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  funext it jd
  rcases it with ⟨i,t⟩
  fin_cases i
  · change remainingMatrix v n k2 k3 (0,t) jd = originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) 0 t (finProdFinEquiv jd)
    simpa only [Equiv.symm_apply_apply] using
      (original_remaining_matrix_at v n k2 k3 hk 0 t (finProdFinEquiv jd)).symm
  · rfl
  · rfl
  · rfl
  · change remainingMatrix v n k2 k3 (1,t) jd = originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) 1 t (finProdFinEquiv jd)
    simpa only [Equiv.symm_apply_apply] using
      (original_remaining_matrix_at v n k2 k3 hk 1 t (finProdFinEquiv jd)).symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

def serializedModel (v N Y Z : K) : Matrix (Fin 44) (Fin 44) K := fun i j =>
  model v N Y Z (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
theorem actual_serialized_matrix (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) :
    serializedMatrix v n k2 k3 = serializedModel v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  unfold serializedMatrix serializedModel
  rw [actual_source_matrix v n k2 k3 hk]
#print axioms actual_source_matrix
#print axioms actual_serialized_matrix
end
end JonesRec.Skein.K811PhysicalSecondMatrixModel
