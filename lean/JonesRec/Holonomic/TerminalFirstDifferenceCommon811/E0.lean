import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N0
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N1
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N2

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E0
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
set_option linter.unusedSimpArgs false
theorem denominator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator0*eval ![v,N,X] poly0=eval ![v,N,X] poly4 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator0,poly0,poly4,eval] <;> ring
theorem numerator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator0*eval ![v,N,X] poly0=eval ![v,N,X] poly1 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator0,poly0,poly1,eval] <;> ring
theorem denominator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator1*eval ![v,N,X] poly2=eval ![v,N,X] poly4 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator1,poly2,poly4,eval] <;> ring
theorem numerator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator1*eval ![v,N,X] poly2=eval ![v,N,X] poly3 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator1,poly2,poly3,eval] <;> ring
theorem denominator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator2*eval ![v,N,X] poly5=eval ![v,N,X] poly4 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator2,poly5,poly4,eval] <;> ring
theorem numerator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator2*eval ![v,N,X] poly5=eval ![v,N,X] poly6 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator2,poly5,poly6,eval] <;> ring
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly1 + eval ![v,N,X] poly3=eval ![v,N,X] poly6 := by
  simp [poly1,poly3,poly6,eval] <;> ring
theorem common_binding (v N X : K) :
    eval ![v,N,X] poly4=commonProduct4 v N X := by
  simp [poly4,commonProduct4,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly4 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct4
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 4 (h.nonzero 17 (by decide)))) (pow_ne_zero 4 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value0 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value1 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value2 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value0 v N X=eval ![v,N,X] poly1/eval ![v,N,X] poly4 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator0 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N0.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N0.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator0/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator0 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value1 v N X=eval ![v,N,X] poly3/eval ![v,N,X] poly4 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator1 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N1.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N1.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator1/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator1 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value2 v N X=eval ![v,N,X] poly6/eval ![v,N,X] poly4 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator2 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N2.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N2.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator2/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator2 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  rw [hf0,hf1,hf2]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E0
