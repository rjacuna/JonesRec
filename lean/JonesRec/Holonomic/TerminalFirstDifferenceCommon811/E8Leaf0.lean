import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E8.E8Leaf0
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem denominator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator22*eval ![v,N,X] poly52=eval ![v,N,X] poly55 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator22,poly52,poly55,eval] <;> ring
#print axioms denominator0
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E8.E8Leaf0
