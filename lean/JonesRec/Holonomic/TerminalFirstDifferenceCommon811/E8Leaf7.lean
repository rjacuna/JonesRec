import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E8.E8Leaf7
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem common_binding (v N X : K) :
    eval ![v,N,X] poly55=commonProduct55 v N X := by
  simp [poly55,commonProduct55,TerminalFirstGuards811.factor_binding,eval] <;> ring

#print axioms common_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E8.E8Leaf7
