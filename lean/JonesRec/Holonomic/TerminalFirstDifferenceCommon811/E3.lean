import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N11
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N12
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N13
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N14
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N15
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N16
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf3
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf4
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf5
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf6
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf7
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf8
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf9
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf10
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf11
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf12
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3Leaf13

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
export E3Leaf0 (denominator0)
export E3Leaf1 (numerator0)
export E3Leaf2 (denominator1)
export E3Leaf3 (numerator1)
export E3Leaf4 (denominator2)
export E3Leaf5 (numerator2)
export E3Leaf6 (denominator3)
export E3Leaf7 (numerator3)
export E3Leaf8 (denominator4)
export E3Leaf9 (numerator4)
export E3Leaf10 (denominator5)
export E3Leaf11 (numerator5)
export E3Leaf12 (cleared_sum)
export E3Leaf13 (common_binding)
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly35 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct35
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 17 (by decide)))) (pow_ne_zero 4 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 2 (h.nonzero 5 (by decide)))) (pow_ne_zero 2 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value11 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value12 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value13 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value14 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value15 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value16 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value11 v N X=eval ![v,N,X] poly26/eval ![v,N,X] poly35 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator11 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N11.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N11.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator11/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator11 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value12 v N X=eval ![v,N,X] poly28/eval ![v,N,X] poly35 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator12 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N12.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N12.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator12/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator12 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value13 v N X=eval ![v,N,X] poly30/eval ![v,N,X] poly35 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator13 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N13.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N13.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator13/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator13 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  have hf3 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value14 v N X=eval ![v,N,X] poly32/eval ![v,N,X] poly35 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator14 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N14.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N14.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator14/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator14 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator3 v N X),numerator3]
  have hf4 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value15 v N X=eval ![v,N,X] poly34/eval ![v,N,X] poly35 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator15 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N15.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N15.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator15/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator15 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator4 v N X),numerator4]
  have hf5 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value16 v N X=eval ![v,N,X] poly37/eval ![v,N,X] poly35 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator16 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N16.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N16.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator16/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator16 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator5 v N X),numerator5]
  rw [hf0,hf1,hf2,hf3,hf4,hf5]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E3
