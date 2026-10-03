import JonesRec.Holonomic.TerminalFirstShiftBinding811.Denominators
import JonesRec.Holonomic.TerminalFirstBindings811

namespace JonesRec.Holonomic.TerminalFirstDeltaBinding811.Denominators
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem binding12 (v N X : K) :
    eval ![v,N,X] originalDenominator12=denominatorProduct12 v N X := by
  simp [originalDenominator12,denominatorProduct12,TerminalFirstGuards811.factor_binding,eval] <;> ring
#print axioms binding12
theorem binding13 (v N X : K) :
    eval ![v,N,X] originalDenominator13=denominatorProduct13 v N X := by
  simp [originalDenominator13,denominatorProduct13,TerminalFirstGuards811.factor_binding,eval] <;> ring
#print axioms binding13
theorem binding30 (v N X : K) :
    eval ![v,N,X] originalDenominator30=denominatorProduct30 v N X := by
  simp [originalDenominator30,denominatorProduct30,TerminalFirstGuards811.factor_binding,eval] <;> ring
#print axioms binding30
end
end JonesRec.Holonomic.TerminalFirstDeltaBinding811.Denominators
