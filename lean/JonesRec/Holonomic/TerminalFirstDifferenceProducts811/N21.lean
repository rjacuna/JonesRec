import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.FactorData

namespace JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open FactorData
theorem numerator_binding (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator21=newNumeratorProduct21 v N X := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator21,newNumeratorProduct21,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct21 v N X := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21,JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct21,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_regular (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct21 v N X ≠ 0 := by
  unfold JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct21
  exact (by norm_num : (1 : K) ≠ 0)
#print axioms denominator_binding
#print axioms denominator_regular
#print axioms numerator_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21
