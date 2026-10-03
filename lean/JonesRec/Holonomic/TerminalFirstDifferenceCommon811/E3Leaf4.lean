import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf4
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem denominator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator13*eval ![v,N,X] poly29=eval ![v,N,X] poly35 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator13,poly29,poly35,eval] <;> ring
#print axioms denominator2
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf4
