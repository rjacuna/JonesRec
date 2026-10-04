import JonesRec.Skein.K811PhysicalTerminalSparse00
import JonesRec.Skein.K811PhysicalTerminalSparse01
import JonesRec.Skein.K811PhysicalTerminalSparse02
import JonesRec.Skein.K811PhysicalTerminalSparse03
import JonesRec.Skein.K811PhysicalTerminalSparse04
import JonesRec.Skein.K811PhysicalTerminalSparse05
import JonesRec.Skein.K811PhysicalTerminalSparse06
import JonesRec.Skein.K811PhysicalTerminalSparse07
import JonesRec.Skein.K811PhysicalTerminalSparse08
import JonesRec.Skein.K811PhysicalTerminalSparse09
import JonesRec.Skein.K811PhysicalTerminalSparse10
import JonesRec.Skein.K811PhysicalTerminalSparse11
import JonesRec.Skein.K811PhysicalInteriorActual44
namespace JonesRec.Skein.K811PhysicalTerminalActualContractions
open Holonomic.PhysicalSecondScalarAssembly811 Holonomic.PhysicalCoupledColorDecomposition811
open Holonomic.PhysicalSecondPrimitiveData811
set_option maxHeartbeats 0
noncomputable section
variable {K : Type*} [Field K]
def firstRole12 (v N Y Z : K) : Fin 12 → K := ![K811PhysicalTerminalSparse00.firstSparse v N Y Z,K811PhysicalTerminalSparse01.firstSparse v N Y Z,K811PhysicalTerminalSparse02.firstSparse v N Y Z,K811PhysicalTerminalSparse03.firstSparse v N Y Z,K811PhysicalTerminalSparse04.firstSparse v N Y Z,K811PhysicalTerminalSparse05.firstSparse v N Y Z,K811PhysicalTerminalSparse06.firstSparse v N Y Z,K811PhysicalTerminalSparse07.firstSparse v N Y Z,K811PhysicalTerminalSparse08.firstSparse v N Y Z,K811PhysicalTerminalSparse09.firstSparse v N Y Z,K811PhysicalTerminalSparse10.firstSparse v N Y Z,K811PhysicalTerminalSparse11.firstSparse v N Y Z]
def quotientRole12 (v N Y Z : K) : Fin 12 → K := ![K811PhysicalTerminalSparse00.quotientSparse v N Y Z,K811PhysicalTerminalSparse01.quotientSparse v N Y Z,K811PhysicalTerminalSparse02.quotientSparse v N Y Z,K811PhysicalTerminalSparse03.quotientSparse v N Y Z,K811PhysicalTerminalSparse04.quotientSparse v N Y Z,K811PhysicalTerminalSparse05.quotientSparse v N Y Z,K811PhysicalTerminalSparse06.quotientSparse v N Y Z,K811PhysicalTerminalSparse07.quotientSparse v N Y Z,K811PhysicalTerminalSparse08.quotientSparse v N Y Z,K811PhysicalTerminalSparse09.quotientSparse v N Y Z,K811PhysicalTerminalSparse10.quotientSparse v N Y Z,K811PhysicalTerminalSparse11.quotientSparse v N Y Z]
def old_fluxRole12 (v N Y Z : K) : Fin 12 → K := ![K811PhysicalTerminalSparse00.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse01.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse02.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse03.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse04.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse05.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse06.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse07.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse08.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse09.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse10.old_fluxSparse v N Y Z,K811PhysicalTerminalSparse11.old_fluxSparse v N Y Z]
theorem actual_quotient_role (v : K) (n k3 : ℕ) : Matrix.vecMul (momentRow v (v^n) ((v^n)^2) (K811PhysicalColorRowLiterals.literalQuotient130 v (v^n) ((v^k3)^2))) (endpointMatrix v n k3) = quotientRole12 v (v^n) ((v^n)^2) ((v^k3)^2) := by
  rw [K811PhysicalInteriorActual44.moment_vector]
  funext j
  fin_cases j
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨0, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse00.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse00.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨1, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse01.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse01.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨2, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse02.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse02.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨3, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse03.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse03.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨4, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse04.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse04.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨5, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse05.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse05.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨6, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse06.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse06.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨7, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse07.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse07.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨8, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse08.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse08.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨9, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse09.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse09.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨10, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse10.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse10.quotient_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalInteriorModel.momentSparse44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨11, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse11.quotientSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse11.quotient_contraction _ _ _ _
#print axioms actual_quotient_role
theorem actual_old_flux_role (v : K) (n k3 : ℕ) : Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (endpointMatrix v n k3) = old_fluxRole12 v (v^n) ((v^n)^2) ((v^k3)^2) := by
  funext j
  fin_cases j
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨0, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse00.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse00.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨1, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse01.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse01.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨2, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse02.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse02.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨3, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse03.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse03.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨4, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse04.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse04.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨5, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse05.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse05.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨6, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse06.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse06.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨7, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse07.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse07.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨8, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse08.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse08.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨9, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse09.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse09.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨10, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse10.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse10.old_flux_contraction _ _ _ _
  · change Matrix.vecMul (originalPrimitiveRow v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨11, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse11.old_fluxSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse11.old_flux_contraction _ _ _ _
#print axioms actual_old_flux_role
variable [Algebra ℚ K]
theorem actual_first_role (v : K) [Ore.QGeneric v] (n k3 : ℕ) : Matrix.vecMul (originalFirstRow44 v (v^n) ((v^n)^2) ((v^k3)^2)) (endpointMatrix v n k3) = firstRole12 v (v^n) ((v^n)^2) ((v^k3)^2) := by
  rw [K811PhysicalFirstRow44.actual_first44]
  funext j
  fin_cases j
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨0, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse00.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse00.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨1, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse01.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse01.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨2, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse02.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse02.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨3, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse03.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse03.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨4, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse04.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse04.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨5, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse05.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse05.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨6, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse06.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse06.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨7, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse07.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse07.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨8, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse08.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse08.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨9, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse09.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse09.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨10, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse10.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse10.first_contraction _ _ _ _
  · change Matrix.vecMul (K811PhysicalFirstRow44.literalFirst44 v (v^n) ((v^n)^2) ((v^k3)^2)) (Holonomic.TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2)) (⟨11, by decide⟩ : Fin 12) = K811PhysicalTerminalSparse11.firstSparse v (v^n) ((v^n)^2) ((v^k3)^2)
    exact K811PhysicalTerminalSparse11.first_contraction _ _ _ _
#print axioms actual_first_role
end
end JonesRec.Skein.K811PhysicalTerminalActualContractions
