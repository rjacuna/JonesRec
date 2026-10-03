import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf1
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator11*eval ![v,N,X] poly25=eval ![v,N,X] poly26 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator11,poly25,poly26,eval] <;> ring
#print axioms numerator0
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf1
