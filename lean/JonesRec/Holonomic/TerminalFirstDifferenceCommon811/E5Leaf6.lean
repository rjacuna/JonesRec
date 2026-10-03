import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5.E5Leaf6
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly45 + eval ![v,N,X] poly46=eval ![v,N,X] poly49 := by
  simp [poly49,poly45,poly46,eval] <;> ring
#print axioms cleared_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5.E5Leaf6
