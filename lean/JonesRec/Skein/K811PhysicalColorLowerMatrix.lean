import JonesRec.Skein.K811PhysicalColorLowerSlot2
namespace JonesRec.Skein.K811PhysicalColorLowerMatrix
open Holonomic.PhysicalSecondPrimitiveData811 Holonomic.PhysicalCoupledRow174811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
/-- The actual serialized lower-face matrix applied to the original F14 flux.
This definition retains the true mixed/self source channels; it is not the C-row literal. -/
def lowerModel (v N Z : K) : Fin 32 → K := ![0,0,-(originalPrimitive0 v N 1 Z),-(originalPrimitive0 v N 1 Z),originalPrimitive4 v N 1 Z,originalPrimitive4 v N 1 Z,-(originalPrimitive1 v N 1 Z)+(originalPrimitive5 v N 1 Z),-(originalPrimitive1 v N 1 Z)+(originalPrimitive5 v N 1 Z),-(originalPrimitive2 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive4 v N 1 Z),-(originalPrimitive2 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive4 v N 1 Z),-(originalPrimitive3 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive5 v N 1 Z),-(originalPrimitive3 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive5 v N 1 Z),0,0,-(originalPrimitive6 v N 1 Z),-(originalPrimitive6 v N 1 Z),originalPrimitive4 v N 1 Z,originalPrimitive4 v N 1 Z,-(originalPrimitive7 v N 1 Z)+(originalPrimitive10 v N 1 Z),-(originalPrimitive7 v N 1 Z)+(originalPrimitive10 v N 1 Z),0,0,-(originalPrimitive8 v N 1 Z)-(Holonomic.SecondSourceLower811.selfClosedFactor v N)*(originalPrimitive11 v N 1 Z),-(originalPrimitive8 v N 1 Z)-(Holonomic.SecondSourceLower811.selfClosedFactor v N)*(originalPrimitive11 v N 1 Z),-(originalPrimitive2 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive4 v N 1 Z),-(originalPrimitive2 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive4 v N 1 Z),-(originalPrimitive9 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive10 v N 1 Z)-(Holonomic.SecondSourceLower811.selfTopFactor v N)*(originalPrimitive11 v N 1 Z),-(originalPrimitive9 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive10 v N 1 Z)-(Holonomic.SecondSourceLower811.selfTopFactor v N)*(originalPrimitive11 v N 1 Z),-(originalPrimitive12 v N 1 Z),-(originalPrimitive12 v N 1 Z),-(originalPrimitive13 v N 1 Z),-(originalPrimitive13 v N 1 Z)]
theorem actual_lower_model (v N Z : K) :
    lowerRow32 v N (originalPrimitiveRow v N 1 Z) = lowerModel v N Z := by
  funext j
  fin_cases j <;>
    norm_num [lowerRow32,lowerModel,Matrix.vecMul,dotProduct,
      Holonomic.SecondSourceLower811.serializedLowerMatrix,
      Holonomic.SecondSourceLower811.lowerMatrix,
      Holonomic.SecondSourceLower811.lowerIncidentMatrix,
      originalPrimitiveRow,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat] <;> ring
#print axioms actual_lower_model
end
end JonesRec.Skein.K811PhysicalColorLowerMatrix
