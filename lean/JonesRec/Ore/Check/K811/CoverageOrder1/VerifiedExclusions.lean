import JonesRec.Ore.Check.K811.CoverageOrder1.Actual
import JonesRec.Ore.Check.K811.CoverageOrder1.Choices
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class1Rows.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class2CommonCached.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class3CommonCached.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class4CommonCached.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class5CommonCached.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class6CommonCached.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class7CommonCached.Actual
import JonesRec.Ore.Check.K811.SplitOrder1Class8CommonCached.Actual
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
open JonesRec.Ore.Native JonesRec.Ore.Sys
namespace JonesRec.Ore.Sys.K811Q2Order1
open JonesRec.Ore.DCurv JonesRec.Ore.ListPoly
theorem actual_all_classes_excluded : ∀ t ∈ choices c.roots0 c.k,
  0 ≤ c.dcl (List.replicate c.orbits.length 0) t → Excluded t := by
  apply all_classes_excluded
  · exact JonesRec.Ore.Sys.K811Q2Order1Class0.class_excluded_0
  · exact JonesRec.Ore.Sys.K811Q2Order1Class1.class_excluded_1
  · exact JonesRec.Ore.Sys.K811Q2Order1Class2.class_excluded_2
  · exact JonesRec.Ore.Sys.K811Q2Order1Class3.class_excluded_3
  · exact JonesRec.Ore.Sys.K811Q2Order1Class4.class_excluded_4
  · exact JonesRec.Ore.Sys.K811Q2Order1Class5.class_excluded_5
  · exact JonesRec.Ore.Sys.K811Q2Order1Class6.class_excluded_6
  · exact JonesRec.Ore.Sys.K811Q2Order1Class7.class_excluded_7
  · exact JonesRec.Ore.Sys.K811Q2Order1Class8.class_excluded_8
theorem actual_no_right_factor_order1 (hfact : SysFacts c sourceRows) :
    ∀ Y G : Dg (2 : ℚ), ExactOrd G 1 → specAt 2 JonesRec.Ore.Check.K811.Ahat ≠ Y * G := by
  refine no_rightFactor_of_system_with_class_exclusions c h (by norm_num [c]) (by decide +kernel) (by decide +kernel)
    (specAt 2 JonesRec.Ore.Check.K811.Ahat) sourceRows ?_ ?_ JonesRec.Ore.Check.K811.specAt_tc source_coverage hfact actual_all_classes_excluded
  · intro i _
    exact JonesRec.Ore.Check.K811.coeff_specAt_Ahat i
  · change ExactOrd (specAt 2 JonesRec.Ore.Check.K811.Ahat) 13
    refine ⟨?_, JonesRec.Ore.Check.K811.specAt_lc⟩
    intro i hi
    rw [specAt, coeff_redMap, JonesRec.Ore.Check.K811.Ahat_exactOrd.1 i hi, redq_zero, map_zero]

end JonesRec.Ore.Sys.K811Q2Order1


#print axioms JonesRec.Ore.Sys.K811Q2Order1.actual_all_classes_excluded
#print axioms JonesRec.Ore.Sys.K811Q2Order1.actual_no_right_factor_order1
