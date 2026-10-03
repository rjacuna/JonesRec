import JonesRec.Holonomic.TerminalFirstShiftBinding811.R0C0
import JonesRec.Holonomic.TerminalFirstShiftBinding811.R0C1
import JonesRec.Holonomic.TerminalFirstShiftBinding811.R0C2
import JonesRec.Holonomic.TerminalFirstShiftBinding811.R0C3
import JonesRec.Holonomic.TerminalFirstShiftBinding811.R1C2
import JonesRec.Holonomic.TerminalFirstShiftBinding811.R1C3

namespace JonesRec.Holonomic.TerminalFirstShiftBinding811
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem original_shift_factor (v N X : K) (h : Regular v N X) (r : Fin 2) :
    physicalFlux4 v N (v^2*X) r=
      fun c => preproductD v N X * dividedFlux4 v N X r c := by
  funext c
  fin_cases r <;> fin_cases c
  · exact R0C0.original_factor v N X h
  · exact R0C1.original_factor v N X h
  · exact R0C2.original_factor v N X h
  · exact R0C3.original_factor v N X h
  · simp [physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,valueOpt]
  · simp [physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,valueOpt]
  · exact R1C2.original_factor v N X h
  · exact R1C3.original_factor v N X h
theorem preproduct_raw_identity (v N X : K) :
    preproductD v N X=
      -(X-N^2)*(v^2*X-1)^2*(v^4*N^2*X-1)/
        (N^2*X^2*(v-1)^4*(v+1)^4) := by
  change eval ![v,N,X] originalNumerator45/eval ![v,N,X] originalDenominator45 = _
  rw [Denominators.binding45]
  have hn : eval ![v,N,X] originalNumerator45 =
      -(X-N^2)*(v^2*X-1)^2*(v^4*N^2*X-1) := by
    simp [originalNumerator45,eval] <;> ring
  have hd : denominatorProduct45 v N X = N^2*X^2*(v-1)^4*(v+1)^4 := by
    have f0 : factorValue v N X 0 = X := by simpa using TerminalFirstGuards811.factor_binding v N X 0
    have f15 : factorValue v N X 15 = N := by simpa using TerminalFirstGuards811.factor_binding v N X 15
    have f17 : factorValue v N X 17 = v-1 := by simpa using TerminalFirstGuards811.factor_binding v N X 17
    have f18 : factorValue v N X 18 = v+1 := by simpa using TerminalFirstGuards811.factor_binding v N X 18
    rw [denominatorProduct45,f0,f15,f17,f18]
    ring
  rw [hn,hd]
#print axioms original_shift_factor
#print axioms preproduct_raw_identity
end
end JonesRec.Holonomic.TerminalFirstShiftBinding811
