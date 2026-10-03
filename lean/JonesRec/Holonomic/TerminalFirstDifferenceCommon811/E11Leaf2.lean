import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf2
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem denominator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator29*eval ![v,N,X] poly38=eval ![v,N,X] poly68 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator29,poly38,poly68,eval] <;> ring
#print axioms denominator1
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf2
