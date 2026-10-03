import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.FactorData

namespace JonesRec.Holonomic.TerminalFirstDifferenceProducts811.O12
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open FactorData
theorem numerator_binding (v N X : K) :
    eval ![v,N,X] originalNumerator12=oldNumeratorProduct12 v N X := by
  simp [originalNumerator12,oldNumeratorProduct12,TerminalFirstGuards811.factor_binding,eval,core2] <;> ring
#print axioms numerator_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceProducts811.O12
