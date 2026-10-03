import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf8
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem denominator4 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator15*eval ![v,N,X] poly33=eval ![v,N,X] poly35 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator15,poly33,poly35,eval] <;> ring
#print axioms denominator4
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf8
