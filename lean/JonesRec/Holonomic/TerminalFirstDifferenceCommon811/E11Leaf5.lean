import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf5
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator30*eval ![v,N,X] poly69=eval ![v,N,X] poly70 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator30,poly69,poly70,eval] <;> ring
#print axioms numerator2
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf5
