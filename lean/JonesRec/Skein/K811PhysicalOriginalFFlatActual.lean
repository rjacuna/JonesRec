import JonesRec.Skein.K811PhysicalOriginalFFlat00
import JonesRec.Skein.K811PhysicalOriginalFFlat01
import JonesRec.Skein.K811PhysicalOriginalFFlat02
import JonesRec.Skein.K811PhysicalOriginalFFlat03
import JonesRec.Skein.K811PhysicalOriginalFFlat04
import JonesRec.Skein.K811PhysicalOriginalFFlat05
import JonesRec.Skein.K811PhysicalOriginalFFlat06
import JonesRec.Skein.K811PhysicalOriginalFFlat07
import JonesRec.Skein.K811PhysicalOriginalFFlat08
import JonesRec.Skein.K811PhysicalOriginalFFlat09
import JonesRec.Skein.K811PhysicalOriginalFFlat10
import JonesRec.Skein.K811PhysicalOriginalFFlat11
import JonesRec.Skein.K811PhysicalOriginalFFlat12
import JonesRec.Skein.K811PhysicalOriginalFFlat13
namespace JonesRec.Skein.K811PhysicalOriginalFFlatActual
open Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data (Regular)
open K811PhysicalOriginalFFlatData
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 0
def original14 (v N Y Z : K) : Fin 14 → K := ![originalPrimitive0 v N Y Z,originalPrimitive1 v N Y Z,originalPrimitive2 v N Y Z,originalPrimitive3 v N Y Z,originalPrimitive4 v N Y Z,originalPrimitive5 v N Y Z,originalPrimitive6 v N Y Z,originalPrimitive7 v N Y Z,originalPrimitive8 v N Y Z,originalPrimitive9 v N Y Z,originalPrimitive10 v N Y Z,originalPrimitive11 v N Y Z,originalPrimitive12 v N Y Z,originalPrimitive13 v N Y Z]
def flat14 (v N Y Z : K) : Fin 14 → K := ![flatValue0 v N Y Z,flatValue1 v N Y Z,flatValue2 v N Y Z,flatValue3 v N Y Z,flatValue4 v N Y Z,flatValue5 v N Y Z,flatValue6 v N Y Z,flatValue7 v N Y Z,flatValue8 v N Y Z,flatValue9 v N Y Z,flatValue10 v N Y Z,flatValue11 v N Y Z,flatValue12 v N Y Z,flatValue13 v N Y Z]
theorem original14_eq_flat (v N Y Z : K) (h : Regular v N Y Z) : original14 v N Y Z = flat14 v N Y Z := by
  funext j
  fin_cases j
  · change originalPrimitive0 v N Y Z = flatValue0 v N Y Z
    exact K811PhysicalOriginalFFlat00.source_flat v N Y Z h
  · change originalPrimitive1 v N Y Z = flatValue1 v N Y Z
    exact K811PhysicalOriginalFFlat01.source_flat v N Y Z h
  · change originalPrimitive2 v N Y Z = flatValue2 v N Y Z
    exact K811PhysicalOriginalFFlat02.source_flat v N Y Z h
  · change originalPrimitive3 v N Y Z = flatValue3 v N Y Z
    exact K811PhysicalOriginalFFlat03.source_flat v N Y Z h
  · change originalPrimitive4 v N Y Z = flatValue4 v N Y Z
    exact K811PhysicalOriginalFFlat04.source_flat v N Y Z h
  · change originalPrimitive5 v N Y Z = flatValue5 v N Y Z
    exact K811PhysicalOriginalFFlat05.source_flat v N Y Z h
  · change originalPrimitive6 v N Y Z = flatValue6 v N Y Z
    exact K811PhysicalOriginalFFlat06.source_flat v N Y Z h
  · change originalPrimitive7 v N Y Z = flatValue7 v N Y Z
    exact K811PhysicalOriginalFFlat07.source_flat v N Y Z h
  · change originalPrimitive8 v N Y Z = flatValue8 v N Y Z
    exact K811PhysicalOriginalFFlat08.source_flat v N Y Z h
  · change originalPrimitive9 v N Y Z = flatValue9 v N Y Z
    exact K811PhysicalOriginalFFlat09.source_flat v N Y Z h
  · change originalPrimitive10 v N Y Z = flatValue10 v N Y Z
    exact K811PhysicalOriginalFFlat10.source_flat v N Y Z h
  · change originalPrimitive11 v N Y Z = flatValue11 v N Y Z
    exact K811PhysicalOriginalFFlat11.source_flat v N Y Z h
  · change originalPrimitive12 v N Y Z = flatValue12 v N Y Z
    exact K811PhysicalOriginalFFlat12.source_flat v N Y Z h
  · change originalPrimitive13 v N Y Z = flatValue13 v N Y Z
    exact K811PhysicalOriginalFFlat13.source_flat v N Y Z h
#print axioms original14_eq_flat
theorem actual_original14_flat (v : K) (hv : Transcendental ℚ v) (n k2 k3 : ℕ) : original14 v (v^n) ((v^k2)^2) ((v^k3)^2) = flat14 v (v^n) ((v^k2)^2) ((v^k3)^2) :=
  original14_eq_flat _ _ _ _ (Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards.actual_regular v hv n k2 k3)
#print axioms actual_original14_flat
end
end JonesRec.Skein.K811PhysicalOriginalFFlatActual
