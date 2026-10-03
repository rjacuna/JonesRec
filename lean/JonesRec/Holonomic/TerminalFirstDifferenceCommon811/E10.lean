import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf3
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf4
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf5
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf6
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10Leaf7

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
export E10Leaf0 (denominator0)
export E10Leaf1 (numerator0)
export E10Leaf2 (denominator1)
export E10Leaf3 (numerator1)
export E10Leaf4 (denominator2)
export E10Leaf5 (numerator2)
export E10Leaf6 (cleared_sum)
export E10Leaf7 (common_binding)
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly65 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct65
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 19 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X=eval ![v,N,X] poly51/eval ![v,N,X] poly65 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator21/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X=eval ![v,N,X] poly51/eval ![v,N,X] poly65 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator21/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X=eval ![v,N,X] poly51/eval ![v,N,X] poly65 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator21/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  rw [hf0]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E10
