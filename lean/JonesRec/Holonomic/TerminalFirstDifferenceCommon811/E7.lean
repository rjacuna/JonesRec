import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.Data
import JonesRec.Holonomic.FirstFluxCommonDenominator
import JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7Leaf0
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7Leaf1
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7Leaf2
import JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7Leaf3

namespace JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
open Data
export E7Leaf0 (denominator0)
export E7Leaf1 (numerator0)
export E7Leaf2 (cleared_sum)
export E7Leaf3 (common_binding)
theorem common_regular (v N X : K) (h : Regular v N X) :
    eval ![v,N,X] poly50 ≠ 0 := by
  rw [common_binding]
  unfold commonProduct50
  exact (by norm_num : (1 : K) ≠ 0)
theorem reduced_sum (v N X : K) (h : Regular v N X) :
    (0 : K)=JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X := by
  have hD := common_regular v N X h
  have hf0 : JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.value21 v N X=eval ![v,N,X] poly51/eval ![v,N,X] poly50 := by
    have hb : eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 ≠ 0 := by
      rw [JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_binding]
      exact JonesRec.Holonomic.TerminalFirstDifferenceProducts811.N21.denominator_regular v N X h
    change eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.numerator21/eval ![v,N,X] JonesRec.Holonomic.TerminalFirstDifferenceRecipes811.denominator21 = _
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ hb hD (denominator0 v N X),numerator0]
  rw [hf0]
  rw [← cleared_sum]
  simp
#print axioms reduced_sum
end
end JonesRec.Holonomic.TerminalFirstDifferenceCommon811.E7
