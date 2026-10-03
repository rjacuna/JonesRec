import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.FactorData

namespace JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N19
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open FactorData
theorem numerator_binding (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator19=newNumeratorProduct19 v N X := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator19,newNumeratorProduct19,TerminalFirstGuards811.factor_binding,eval,core5,core9] <;> ring
theorem denominator_binding (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator19=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct19 v N X := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator19,JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct19,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_regular (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct19 v N X ≠ 0 := by
  unfold JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominatorProduct19
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
#print axioms denominator_binding
#print axioms denominator_regular
#print axioms numerator_binding
end
end JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N19
