import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N10
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N19
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N20
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf3
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf4
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf5
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf6
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5Leaf7

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
export E5Leaf0 (denominator0)
export E5Leaf1 (numerator0)
export E5Leaf2 (denominator1)
export E5Leaf3 (numerator1)
export E5Leaf4 (denominator2)
export E5Leaf5 (numerator2)
export E5Leaf6 (cleared_sum)
export E5Leaf7 (common_binding)
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly47 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct47
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 16 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 19 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 2 (h.nonzero 5 (by decide)))) (pow_ne_zero 2 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value10 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value19 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value20 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value10 v N X=eval ![v,N,X] poly45/eval ![v,N,X] poly47 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator10 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N10.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N10.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator10/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator10 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value19 v N X=eval ![v,N,X] poly46/eval ![v,N,X] poly47 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator19 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N19.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N19.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator19/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator19 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value20 v N X=eval ![v,N,X] poly49/eval ![v,N,X] poly47 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator20 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N20.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N20.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator20/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator20 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  rw [hf0,hf1,hf2]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E5
