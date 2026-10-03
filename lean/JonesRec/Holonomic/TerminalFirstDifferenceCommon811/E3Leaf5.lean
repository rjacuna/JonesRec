import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf5
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator13*eval ![v,N,X] poly29=eval ![v,N,X] poly30 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator13,poly29,poly30,eval] <;> ring
#print axioms numerator2
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf5
