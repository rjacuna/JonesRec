import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7.E7Leaf2
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem cleared_sum (v N X : K) :
    (0 : K)=eval ![v,N,X] poly51 := by
  simp [poly51,eval] <;> ring
#print axioms cleared_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7.E7Leaf2
