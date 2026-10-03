import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf7
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator3 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator14*eval ![v,N,X] poly31=eval ![v,N,X] poly32 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator14,poly31,poly32,eval] <;> ring
#print axioms numerator3
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf7
