import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N2
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N17
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N18
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf3
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf4
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf5
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf6
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4Leaf7

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
export E4Leaf0 (denominator0)
export E4Leaf1 (numerator0)
export E4Leaf2 (denominator1)
export E4Leaf3 (numerator1)
export E4Leaf4 (denominator2)
export E4Leaf5 (numerator2)
export E4Leaf6 (cleared_sum)
export E4Leaf7 (common_binding)
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly42 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct42
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 16 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 19 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value2 v N X + JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value17 v N X=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value18 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value2 v N X=eval ![v,N,X] poly39/eval ![v,N,X] poly42 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator2 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N2.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N2.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator2/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator2 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  have hf1 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value17 v N X=eval ![v,N,X] poly41/eval ![v,N,X] poly42 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator17 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N17.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N17.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator17/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator17 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator1 v N X),numerator1]
  have hf2 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value18 v N X=eval ![v,N,X] poly44/eval ![v,N,X] poly42 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator18 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N18.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N18.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator18/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator18 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator2 v N X),numerator2]
  rw [hf0,hf1,hf2]
  simp only [← add_div]
  rw [cleared_sum]
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E4
