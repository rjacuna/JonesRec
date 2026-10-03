import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf3
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator12*eval ![v,N,X] poly27=eval ![v,N,X] poly28 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator12,poly27,poly28,eval] <;> ring
#print axioms numerator1
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf3
