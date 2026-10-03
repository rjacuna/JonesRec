import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N7
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N8
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N9
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N10

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E2
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
set_option linter.unusedSimpArgs false
theorem denominator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator7*eval ![v,N,X] poly16=eval ![v,N,X] poly22 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator7,poly16,poly22,eval] <;> ring
theorem numerator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator7*eval ![v,N,X] poly16=eval ![v,N,X] poly17 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator7,poly16,poly17,eval] <;> ring
theorem denominator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator8*eval ![v,N,X] poly18=eval ![v,N,X] poly22 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator8,poly18,poly22,eval] <;> ring
theorem numerator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator8*eval ![v,N,X] poly18=eval ![v,N,X] poly19 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator8,poly18,poly19,eval] <;> ring
theorem denominator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator9*eval ![v,N,X] poly20=eval ![v,N,X] poly22 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator9,poly20,poly22,eval] <;> ring
theorem numerator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator9*eval ![v,N,X] poly20=eval ![v,N,X] poly21 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator9,poly20,poly21,eval] <;> ring
theorem denominator3 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator10*eval ![v,N,X] poly23=eval ![v,N,X] poly22 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator10,poly23,poly22,eval] <;> ring
theorem numerator3 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator10*eval ![v,N,X] poly23=eval ![v,N,X] poly24 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator10,poly23,poly24,eval] <;> ring
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly17 + eval ![v,N,X] poly19 + eval ![v,N,X] poly21=eval ![v,N,X] poly24 := by
  simp [poly24,poly17,poly19,poly21,eval] <;> ring
theorem common_binding (v N X : K) :
    eval ![v,N,X] poly22=commonProduct22 v N X := by
  simp [poly22,commonProduct22,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly22 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct22
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 17 (by decide)))) (pow_ne_zero 4 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value7 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value8 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value9 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value10 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value7 v N X=eval ![v,N,X] poly17/eval ![v,N,X] poly22 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator7 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N7.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N7.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator7/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator7 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value8 v N X=eval ![v,N,X] poly19/eval ![v,N,X] poly22 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator8 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N8.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N8.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator8/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator8 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value9 v N X=eval ![v,N,X] poly21/eval ![v,N,X] poly22 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator9 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N9.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N9.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator9/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator9 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  have hf3 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value10 v N X=eval ![v,N,X] poly24/eval ![v,N,X] poly22 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator10 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N10.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N10.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator10/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator10 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator3 v N X),numerator3]
  rw [hf0,hf1,hf2,hf3]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E2
