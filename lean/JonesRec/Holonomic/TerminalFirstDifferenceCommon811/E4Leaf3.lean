import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf3
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator17*eval ![v,N,X] poly40=eval ![v,N,X] poly41 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator17,poly40,poly41,eval] <;> ring
#print axioms numerator1
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf3
