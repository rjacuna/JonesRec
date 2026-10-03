import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf9
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem numerator4 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator15*eval ![v,N,X] poly33=eval ![v,N,X] poly34 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator15,poly33,poly34,eval] <;> ring
#print axioms numerator4
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf9
