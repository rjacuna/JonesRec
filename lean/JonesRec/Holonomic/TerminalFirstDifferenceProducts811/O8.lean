import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.FactorData

namespace JonesRec.Holonomic.TerminalFirstDifferenceProducts811.O8
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open FactorData
theorem numerator_binding (v N X : K) :
    eval ![v,N,X] originalNumerator8=oldNumeratorProduct8 v N X := by
  simp [originalNumerator8,oldNumeratorProduct8,TerminalFirstGuards811.factor_binding,eval,core1] <;> ring
#print axioms numerator_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceProducts811.O8
