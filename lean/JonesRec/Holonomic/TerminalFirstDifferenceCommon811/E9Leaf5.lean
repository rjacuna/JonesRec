import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9.E9Leaf5
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator27*eval ![v,N,X] poly33=eval ![v,N,X] poly61 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator27,poly33,poly61,eval] <;> ring
#print axioms numerator2
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9.E9Leaf5
