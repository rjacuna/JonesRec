import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf6
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly66 + eval ![v,N,X] poly67=eval ![v,N,X] poly70 := by
  simp [poly66,poly67,poly70,eval] <;> ring
#print axioms cleared_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E11.E11Leaf6
