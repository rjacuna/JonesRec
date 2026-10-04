import JonesRec.Skein.K811PhysicalInteriorModel
import JonesRec.Skein.K811PhysicalInteriorClass00
import JonesRec.Skein.K811PhysicalInteriorClass02
import JonesRec.Skein.K811PhysicalInteriorClass04
import JonesRec.Skein.K811PhysicalInteriorClass06
import JonesRec.Skein.K811PhysicalInteriorClass08
import JonesRec.Skein.K811PhysicalInteriorClass10
import JonesRec.Skein.K811PhysicalInteriorClass12
import JonesRec.Skein.K811PhysicalInteriorClass14
import JonesRec.Skein.K811PhysicalInteriorClass18
import JonesRec.Skein.K811PhysicalInteriorClass22
import JonesRec.Skein.K811PhysicalInteriorClass24
import JonesRec.Skein.K811PhysicalInteriorClass26
import JonesRec.Skein.K811PhysicalInteriorClass30
import JonesRec.Skein.K811PhysicalInteriorClass34
import JonesRec.Skein.K811PhysicalInteriorClass38
import JonesRec.Skein.K811PhysicalInteriorClass40
import JonesRec.Skein.K811PhysicalInteriorClass42
namespace JonesRec.Skein.K811PhysicalInteriorVectorAssembly
open K811PhysicalInteriorModel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
def classTable (v N Y Z : K) : Fin 17 → K := ![classResidual00 v N Y Z,classResidual02 v N Y Z,classResidual04 v N Y Z,classResidual06 v N Y Z,classResidual08 v N Y Z,classResidual10 v N Y Z,classResidual12 v N Y Z,classResidual14 v N Y Z,classResidual18 v N Y Z,classResidual22 v N Y Z,classResidual24 v N Y Z,classResidual26 v N Y Z,classResidual30 v N Y Z,classResidual34 v N Y Z,classResidual38 v N Y Z,classResidual40 v N Y Z,classResidual42 v N Y Z]
def classAddress : Fin 44 → Fin 17 := ![0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,0,0,8,8,2,2,9,9,10,10,11,11,4,4,12,12,6,6,13,13,10,10,14,14,15,15,16,16]
theorem residual_classes (v N Y Z : K) (j : Fin 44) : residual44 v N Y Z j = classTable v N Y Z (classAddress j) := by
  fin_cases j
  · change residual44 v N Y Z (⟨0, by decide⟩ : Fin 44) = classResidual00 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual00]
    dsimp
    ring
  · change residual44 v N Y Z (⟨1, by decide⟩ : Fin 44) = classResidual00 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual00]
    dsimp
    ring
  · change residual44 v N Y Z (⟨2, by decide⟩ : Fin 44) = classResidual02 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual02]
    dsimp
    ring
  · change residual44 v N Y Z (⟨3, by decide⟩ : Fin 44) = classResidual02 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual02]
    dsimp
    ring
  · change residual44 v N Y Z (⟨4, by decide⟩ : Fin 44) = classResidual04 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual04]
    dsimp
    ring
  · change residual44 v N Y Z (⟨5, by decide⟩ : Fin 44) = classResidual04 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual04]
    dsimp
    ring
  · change residual44 v N Y Z (⟨6, by decide⟩ : Fin 44) = classResidual06 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual06]
    dsimp
    ring
  · change residual44 v N Y Z (⟨7, by decide⟩ : Fin 44) = classResidual06 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual06]
    dsimp
    ring
  · change residual44 v N Y Z (⟨8, by decide⟩ : Fin 44) = classResidual08 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual08]
    dsimp
    ring
  · change residual44 v N Y Z (⟨9, by decide⟩ : Fin 44) = classResidual08 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual08]
    dsimp
    ring
  · change residual44 v N Y Z (⟨10, by decide⟩ : Fin 44) = classResidual10 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual10]
    dsimp
    ring
  · change residual44 v N Y Z (⟨11, by decide⟩ : Fin 44) = classResidual10 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual10]
    dsimp
    ring
  · change residual44 v N Y Z (⟨12, by decide⟩ : Fin 44) = classResidual12 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual12]
    dsimp
    ring
  · change residual44 v N Y Z (⟨13, by decide⟩ : Fin 44) = classResidual12 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual12]
    dsimp
    ring
  · change residual44 v N Y Z (⟨14, by decide⟩ : Fin 44) = classResidual14 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual14]
    dsimp
    ring
  · change residual44 v N Y Z (⟨15, by decide⟩ : Fin 44) = classResidual14 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual14]
    dsimp
    ring
  · change residual44 v N Y Z (⟨16, by decide⟩ : Fin 44) = classResidual00 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual00]
    dsimp
    ring
  · change residual44 v N Y Z (⟨17, by decide⟩ : Fin 44) = classResidual00 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual00]
    dsimp
    ring
  · change residual44 v N Y Z (⟨18, by decide⟩ : Fin 44) = classResidual18 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual18]
    dsimp
    ring
  · change residual44 v N Y Z (⟨19, by decide⟩ : Fin 44) = classResidual18 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual18]
    dsimp
    ring
  · change residual44 v N Y Z (⟨20, by decide⟩ : Fin 44) = classResidual04 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual04]
    dsimp
    ring
  · change residual44 v N Y Z (⟨21, by decide⟩ : Fin 44) = classResidual04 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual04]
    dsimp
    ring
  · change residual44 v N Y Z (⟨22, by decide⟩ : Fin 44) = classResidual22 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual22]
    dsimp
    ring
  · change residual44 v N Y Z (⟨23, by decide⟩ : Fin 44) = classResidual22 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual22]
    dsimp
    ring
  · change residual44 v N Y Z (⟨24, by decide⟩ : Fin 44) = classResidual24 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual24]
    dsimp
    ring
  · change residual44 v N Y Z (⟨25, by decide⟩ : Fin 44) = classResidual24 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual24]
    dsimp
    ring
  · change residual44 v N Y Z (⟨26, by decide⟩ : Fin 44) = classResidual26 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual26]
    dsimp
    ring
  · change residual44 v N Y Z (⟨27, by decide⟩ : Fin 44) = classResidual26 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual26]
    dsimp
    ring
  · change residual44 v N Y Z (⟨28, by decide⟩ : Fin 44) = classResidual08 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual08]
    dsimp
    ring
  · change residual44 v N Y Z (⟨29, by decide⟩ : Fin 44) = classResidual08 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual08]
    dsimp
    ring
  · change residual44 v N Y Z (⟨30, by decide⟩ : Fin 44) = classResidual30 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual30]
    dsimp
    ring
  · change residual44 v N Y Z (⟨31, by decide⟩ : Fin 44) = classResidual30 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual30]
    dsimp
    ring
  · change residual44 v N Y Z (⟨32, by decide⟩ : Fin 44) = classResidual12 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual12]
    dsimp
    ring
  · change residual44 v N Y Z (⟨33, by decide⟩ : Fin 44) = classResidual12 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual12]
    dsimp
    ring
  · change residual44 v N Y Z (⟨34, by decide⟩ : Fin 44) = classResidual34 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual34]
    dsimp
    ring
  · change residual44 v N Y Z (⟨35, by decide⟩ : Fin 44) = classResidual34 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual34]
    dsimp
    ring
  · change residual44 v N Y Z (⟨36, by decide⟩ : Fin 44) = classResidual24 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual24]
    dsimp
    ring
  · change residual44 v N Y Z (⟨37, by decide⟩ : Fin 44) = classResidual24 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual24]
    dsimp
    ring
  · change residual44 v N Y Z (⟨38, by decide⟩ : Fin 44) = classResidual38 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual38]
    dsimp
    ring
  · change residual44 v N Y Z (⟨39, by decide⟩ : Fin 44) = classResidual38 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual38]
    dsimp
    ring
  · change residual44 v N Y Z (⟨40, by decide⟩ : Fin 44) = classResidual40 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual40]
    dsimp
    ring
  · change residual44 v N Y Z (⟨41, by decide⟩ : Fin 44) = classResidual40 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual40]
    dsimp
    ring
  · change residual44 v N Y Z (⟨42, by decide⟩ : Fin 44) = classResidual42 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual42]
    dsimp
    ring
  · change residual44 v N Y Z (⟨43, by decide⟩ : Fin 44) = classResidual42 v N Y Z
    dsimp only [residual44,momentSparse44,fluxSparse44,Holonomic.PhysicalSecondPrimitiveData811.originalPrimitiveRow,K811PhysicalFirstRow44.literalFirst44,classResidual42]
    dsimp
    ring
#print axioms residual_classes
variable [Algebra ℚ K]
theorem actual_residual_zero (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) : residual44 v (v^n) ((v^k2)^2) ((v^k3)^2) j = 0 := by
  rw [residual_classes]
  fin_cases j
  · change classResidual00 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass00.actual_source_zero v hv n k2 k3 hk
  · change classResidual00 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass00.actual_source_zero v hv n k2 k3 hk
  · change classResidual02 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass02.actual_source_zero v hv n k2 k3 hk
  · change classResidual02 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass02.actual_source_zero v hv n k2 k3 hk
  · change classResidual04 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass04.actual_source_zero v hv n k2 k3 hk
  · change classResidual04 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass04.actual_source_zero v hv n k2 k3 hk
  · change classResidual06 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass06.actual_source_zero v hv n k2 k3 hk
  · change classResidual06 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass06.actual_source_zero v hv n k2 k3 hk
  · change classResidual08 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass08.actual_source_zero v hv n k2 k3 hk
  · change classResidual08 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass08.actual_source_zero v hv n k2 k3 hk
  · change classResidual10 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass10.actual_source_zero v hv n k2 k3 hk
  · change classResidual10 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass10.actual_source_zero v hv n k2 k3 hk
  · change classResidual12 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass12.actual_source_zero v hv n k2 k3 hk
  · change classResidual12 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass12.actual_source_zero v hv n k2 k3 hk
  · change classResidual14 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass14.actual_source_zero v hv n k2 k3 hk
  · change classResidual14 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass14.actual_source_zero v hv n k2 k3 hk
  · change classResidual00 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass00.actual_source_zero v hv n k2 k3 hk
  · change classResidual00 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass00.actual_source_zero v hv n k2 k3 hk
  · change classResidual18 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass18.actual_source_zero v hv n k2 k3 hk
  · change classResidual18 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass18.actual_source_zero v hv n k2 k3 hk
  · change classResidual04 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass04.actual_source_zero v hv n k2 k3 hk
  · change classResidual04 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass04.actual_source_zero v hv n k2 k3 hk
  · change classResidual22 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass22.actual_source_zero v hv n k2 k3 hk
  · change classResidual22 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass22.actual_source_zero v hv n k2 k3 hk
  · change classResidual24 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass24.actual_source_zero v hv n k2 k3 hk
  · change classResidual24 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass24.actual_source_zero v hv n k2 k3 hk
  · change classResidual26 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass26.actual_source_zero v hv n k2 k3 hk
  · change classResidual26 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass26.actual_source_zero v hv n k2 k3 hk
  · change classResidual08 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass08.actual_source_zero v hv n k2 k3 hk
  · change classResidual08 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass08.actual_source_zero v hv n k2 k3 hk
  · change classResidual30 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass30.actual_source_zero v hv n k2 k3 hk
  · change classResidual30 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass30.actual_source_zero v hv n k2 k3 hk
  · change classResidual12 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass12.actual_source_zero v hv n k2 k3 hk
  · change classResidual12 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass12.actual_source_zero v hv n k2 k3 hk
  · change classResidual34 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass34.actual_source_zero v hv n k2 k3 hk
  · change classResidual34 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass34.actual_source_zero v hv n k2 k3 hk
  · change classResidual24 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass24.actual_source_zero v hv n k2 k3 hk
  · change classResidual24 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass24.actual_source_zero v hv n k2 k3 hk
  · change classResidual38 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass38.actual_source_zero v hv n k2 k3 hk
  · change classResidual38 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass38.actual_source_zero v hv n k2 k3 hk
  · change classResidual40 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass40.actual_source_zero v hv n k2 k3 hk
  · change classResidual40 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass40.actual_source_zero v hv n k2 k3 hk
  · change classResidual42 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass42.actual_source_zero v hv n k2 k3 hk
  · change classResidual42 v (v^n) ((v^k2)^2) ((v^k3)^2) = 0
    exact K811PhysicalInteriorClass42.actual_source_zero v hv n k2 k3 hk
#print axioms actual_residual_zero
end
end JonesRec.Skein.K811PhysicalInteriorVectorAssembly
