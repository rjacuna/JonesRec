import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf2
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem denominator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator12*eval ![v,N,X] poly27=eval ![v,N,X] poly35 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator12,poly27,poly35,eval] <;> ring
#print axioms denominator1
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf2
