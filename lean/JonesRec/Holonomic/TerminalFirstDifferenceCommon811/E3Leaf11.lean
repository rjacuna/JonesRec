import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf11
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator5 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator16*eval ![v,N,X] poly36=eval ![v,N,X] poly37 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator16,poly36,poly37,eval] <;> ring
#print axioms numerator5
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf11
