import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N25
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N26
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N27
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N28
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf3
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf4
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf5
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf6
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf7
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf8
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9Leaf9

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
export E9Leaf0 (denominator0)
export E9Leaf1 (numerator0)
export E9Leaf2 (denominator1)
export E9Leaf3 (numerator1)
export E9Leaf4 (denominator2)
export E9Leaf5 (numerator2)
export E9Leaf6 (denominator3)
export E9Leaf7 (numerator3)
export E9Leaf8 (cleared_sum)
export E9Leaf9 (common_binding)
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly62 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct62
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 17 (by decide)))) (pow_ne_zero 4 (h.nonzero 18 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value25 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value26 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value27 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value28 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value25 v N X=eval ![v,N,X] poly59/eval ![v,N,X] poly62 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator25 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N25.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N25.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator25/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator25 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value26 v N X=eval ![v,N,X] poly60/eval ![v,N,X] poly62 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator26 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N26.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N26.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator26/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator26 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value27 v N X=eval ![v,N,X] poly61/eval ![v,N,X] poly62 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator27 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N27.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N27.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator27/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator27 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  have hf3 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value28 v N X=eval ![v,N,X] poly64/eval ![v,N,X] poly62 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator28 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N28.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N28.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator28/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator28 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator3 v N X),numerator3]
  rw [hf0,hf1,hf2,hf3]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E9
