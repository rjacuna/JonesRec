import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf4
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem denominator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator18*eval ![v,N,X] poly43=eval ![v,N,X] poly42 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator18,poly43,poly42,eval] <;> ring
#print axioms denominator2
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf4
