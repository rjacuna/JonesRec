import JonesRec.Holonomic.TerminalFirstVolumeBinding811.R0C0
import JonesRec.Holonomic.TerminalFirstVolumeBinding811.R0C1
import JonesRec.Holonomic.TerminalFirstVolumeBinding811.R1C1

namespace JonesRec.Holonomic.TerminalFirstVolumeBinding811
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open scoped Matrix BigOperators
theorem volume_binding (v N X : K) (h : Regular v N X) (r : Fin 2) :
    effectiveIntegrand2 v N X r=
      TerminalFirstFinite811.volumeRow2 v N X (fun i : Fin 7 => scalarConstraint2x8 v N r i.castSucc) := by
  funext c
  fin_cases r <;> fin_cases c
  · exact R0C0.volume_binding v N X h
  · exact R0C1.volume_binding v N X h
  · simp [effectiveIntegrand2,effectiveIntegrand2Ids,effectiveIntegrand2Ids0,effectiveIntegrand2Ids1,TerminalFirstFinite811.volumeRow2,TerminalFirstFinite811.volumeRow4,TerminalFirstFinite811.incidentPair,TerminalFirstState811.retainedVolume,ThirdEndpointSource811.originalShape,ThirdEndpointSource811.originalIncident,Boundary13State811.incident,TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,scalarConstraint2x8,scalarConstraint2x8Ids,scalarConstraint2x8Ids0,scalarConstraint2x8Ids1,valueOpt]
  · exact R1C1.volume_binding v N X h
#print axioms volume_binding
end
end JonesRec.Holonomic.TerminalFirstVolumeBinding811
