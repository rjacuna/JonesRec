import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf7
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem common_binding (v N X : K) :
    eval ![v,N,X] poly68=commonProduct68 v N X := by
  simp [poly68,commonProduct68,TerminalFirstGuards811.factor_binding,eval] <;> ring

#print axioms common_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf7
