import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf1
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator2*eval ![v,N,X] poly38=eval ![v,N,X] poly39 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator2,poly38,poly39,eval] <;> ring
#print axioms numerator0
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf1
