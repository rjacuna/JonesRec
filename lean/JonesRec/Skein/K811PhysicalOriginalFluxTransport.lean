import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
import JonesRec.Holonomic.PhysicalSecondPrimitiveData811
namespace JonesRec.Skein.K811PhysicalOriginalFluxTransport
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondSelectedM811.Assembly
open scoped Matrix BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
/-- Exactly the original nonzero-capable source channels, including duplicated
leaf coordinates. No flux coefficient is dropped by numerical specialization. -/
def originalFlux32 (v N Y Z : K) (i : Fin 32) : K :=
  originalPrimitiveRow v N Y Z (sourceRows32 i)
def explicitFlux32 (v N Y Z : K) : Fin 32 → K := ![originalPrimitive0 v N Y Z,originalPrimitive0 v N Y Z,originalPrimitive1 v N Y Z,originalPrimitive1 v N Y Z,originalPrimitive2 v N Y Z,originalPrimitive2 v N Y Z,originalPrimitive3 v N Y Z,originalPrimitive3 v N Y Z,originalPrimitive4 v N Y Z,originalPrimitive4 v N Y Z,originalPrimitive5 v N Y Z,originalPrimitive5 v N Y Z,originalPrimitive6 v N Y Z,originalPrimitive6 v N Y Z,originalPrimitive7 v N Y Z,originalPrimitive7 v N Y Z,originalPrimitive8 v N Y Z,originalPrimitive8 v N Y Z,originalPrimitive2 v N Y Z,originalPrimitive2 v N Y Z,originalPrimitive9 v N Y Z,originalPrimitive9 v N Y Z,originalPrimitive4 v N Y Z,originalPrimitive4 v N Y Z,originalPrimitive10 v N Y Z,originalPrimitive10 v N Y Z,originalPrimitive11 v N Y Z,originalPrimitive11 v N Y Z,originalPrimitive12 v N Y Z,originalPrimitive12 v N Y Z,originalPrimitive13 v N Y Z,originalPrimitive13 v N Y Z]
theorem originalFlux32_eq (v N Y Z : K) : originalFlux32 v N Y Z = explicitFlux32 v N Y Z := by
  funext i
  fin_cases i <;> rfl
theorem original_flux_support (v N Y Z : K) (a : Fin 44 → K) :
    dotProduct (originalPrimitiveRow v N Y Z) a =
      dotProduct (originalFlux32 v N Y Z) (fun i => a (sourceRows32 i)) := by
  have ha : (fun i : Fin 32 => a (sourceRows32 i)) = ![a 2,a 3,a 6,a 7,a 8,a 9,a 10,a 11,a 12,a 13,a 14,a 15,a 18,a 19,a 22,a 23,a 26,a 27,a 28,a 29,a 30,a 31,a 32,a 33,a 34,a 35,a 38,a 39,a 40,a 41,a 42,a 43] := by
    funext i
    fin_cases i <;> rfl
  rw [originalFlux32_eq,ha]
  norm_num [dotProduct,explicitFlux32,originalPrimitiveRow,sourceRows32,
    Fin.sum_univ_succ,Fin.succ,Matrix.cons_val,Matrix.cons_val_succ,Matrix.cons_val_zero]
  <;> ring!
/-- Transport every actual flux contraction through the already checked
selected finite-source matrix. The matrix is never presumed to shift a source. -/
theorem actual_flux_matrix (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2<n) (Y : K) (j : Fin 44) :
    Matrix.vecMul (originalPrimitiveRow v (v^n) Y ((v^k3)^2))
        (Holonomic.SecondSourceAssembly811.serializedMatrix v n k2 k3) j =
      Matrix.vecMul (originalFlux32 v (v^n) Y ((v^k3)^2))
        (selectedMatrix v (v^n) ((v^k2)^2) ((v^k3)^2)) j := by
  change dotProduct _ _ = dotProduct _ _
  rw [original_flux_support]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  exact congrArg (fun x => originalFlux32 v (v^n) Y ((v^k3)^2) i * x)
    (actual_selected_matrix_at v n k2 k3 hk i j).symm
#print axioms original_flux_support
#print axioms actual_flux_matrix
end
end JonesRec.Skein.K811PhysicalOriginalFluxTransport
