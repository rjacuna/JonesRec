import JonesRec.Holonomic.TerminalFirstDeltaBinding811.Denominators
import JonesRec.Holonomic.TerminalFirstFinite811

namespace JonesRec.Holonomic.TerminalFirstVolumeBinding811.Denominators
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem binding66 (v N X : K) :
    eval ![v,N,X] originalDenominator66=denominatorProduct66 v N X := by
  simp [originalDenominator66,denominatorProduct66,TerminalFirstGuards811.factor_binding,eval] <;> ring
#print axioms binding66
theorem binding67 (v N X : K) :
    eval ![v,N,X] originalDenominator67=denominatorProduct67 v N X := by
  simp [originalDenominator67,denominatorProduct67,TerminalFirstGuards811.factor_binding,eval] <;> ring
#print axioms binding67
theorem binding69 (v N X : K) :
    eval ![v,N,X] originalDenominator69=denominatorProduct69 v N X := by
  simp [originalDenominator69,denominatorProduct69,TerminalFirstGuards811.factor_binding,eval] <;> ring
#print axioms binding69
end
end JonesRec.Holonomic.TerminalFirstVolumeBinding811.Denominators
