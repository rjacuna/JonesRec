import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf12
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly26 + eval ![v,N,X] poly28 + eval ![v,N,X] poly30 + eval ![v,N,X] poly32 + eval ![v,N,X] poly34=eval ![v,N,X] poly37 := by
  simp [poly32,poly34,poly37,poly26,poly28,poly30,eval] <;> ring
#print axioms cleared_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3.E3Leaf12
