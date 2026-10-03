import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf6
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly39 + eval ![v,N,X] poly41=eval ![v,N,X] poly44 := by
  simp [poly41,poly44,poly39,eval] <;> ring
#print axioms cleared_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4.E4Leaf6
