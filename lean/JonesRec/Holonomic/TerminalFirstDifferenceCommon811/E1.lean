import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N3
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N4
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N5
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N6

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E1
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
set_option linter.unusedSimpArgs false
theorem denominator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator3*eval ![v,N,X] poly7=eval ![v,N,X] poly13 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator3,poly7,poly13,eval] <;> ring
theorem numerator0 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator3*eval ![v,N,X] poly7=eval ![v,N,X] poly8 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator3,poly7,poly8,eval] <;> ring
theorem denominator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator4*eval ![v,N,X] poly9=eval ![v,N,X] poly13 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator4,poly9,poly13,eval] <;> ring
theorem numerator1 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator4*eval ![v,N,X] poly9=eval ![v,N,X] poly10 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator4,poly9,poly10,eval] <;> ring
theorem denominator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator5*eval ![v,N,X] poly11=eval ![v,N,X] poly13 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator5,poly11,poly13,eval] <;> ring
theorem numerator2 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator5*eval ![v,N,X] poly11=eval ![v,N,X] poly12 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator5,poly11,poly12,eval] <;> ring
theorem denominator3 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator6*eval ![v,N,X] poly14=eval ![v,N,X] poly13 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator6,poly14,poly13,eval] <;> ring
theorem numerator3 (v N X : K) :
    eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator6*eval ![v,N,X] poly14=eval ![v,N,X] poly15 := by
  simp [JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator6,poly14,poly15,eval] <;> ring
theorem cleared_sum (v N X : K) :
    eval ![v,N,X] poly8 + eval ![v,N,X] poly10 + eval ![v,N,X] poly12=eval ![v,N,X] poly15 := by
  simp [poly8,poly10,poly12,poly15,eval] <;> ring
theorem common_binding (v N X : K) :
    eval ![v,N,X] poly13=commonProduct13 v N X := by
  simp [poly13,commonProduct13,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly13 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct13
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 17 (by decide)))) (pow_ne_zero 4 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value3 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value4 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value5 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value6 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value3 v N X=eval ![v,N,X] poly8/eval ![v,N,X] poly13 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator3 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N3.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N3.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator3/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator3 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value4 v N X=eval ![v,N,X] poly10/eval ![v,N,X] poly13 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator4 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N4.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N4.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator4/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator4 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value5 v N X=eval ![v,N,X] poly12/eval ![v,N,X] poly13 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator5 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N5.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N5.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator5/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator5 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  have hf3 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value6 v N X=eval ![v,N,X] poly15/eval ![v,N,X] poly13 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator6 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N6.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N6.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator6/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator6 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator3 v N X),numerator3]
  rw [hf0,hf1,hf2,hf3]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E1
