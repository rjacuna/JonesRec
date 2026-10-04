import JonesRec.Ore.Check.K811.CoverageOrder2.Actual
import JonesRec.Ore.Check.K811.CoverageOrder2.Choices
import JonesRec.Ore.Check.K811.HistoricalOrder2Class0
import JonesRec.Ore.Check.K811.HistoricalOrder2Class1
import JonesRec.Ore.Check.K811.HistoricalOrder2Class2
import JonesRec.Ore.Check.K811.HistoricalOrder2Class3
import JonesRec.Ore.Check.K811.HistoricalOrder2Class4
import JonesRec.Ore.Check.K811.HistoricalOrder2Class5
import JonesRec.Ore.Check.K811.HistoricalOrder2Class6
import JonesRec.Ore.Check.K811.HistoricalOrder2Class7
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order2
open JonesRec.Ore.DCurv JonesRec.Ore.ListPoly
theorem actual_all_classes_excluded : ∀ t ∈ choices c.roots0 c.k,
  0 ≤ c.dcl (List.replicate c.orbits.length 0) t → Excluded t := by
  apply all_classes_excluded
  · exact JonesRec.Ore.Sys.K811Q2Order2Class0.class_excluded_0
  · exact JonesRec.Ore.Sys.K811Q2Order2Class1.class_excluded_1
  · exact JonesRec.Ore.Sys.K811Q2Order2Class2.class_excluded_2
  · exact JonesRec.Ore.Sys.K811Q2Order2Class3.class_excluded_3
  · exact JonesRec.Ore.Sys.K811Q2Order2Class4.class_excluded_4
  · exact JonesRec.Ore.Sys.K811Q2Order2Class5Historical.class_excluded_5
  · exact JonesRec.Ore.Sys.K811Q2Order2Class6.class_excluded_6
  · exact JonesRec.Ore.Sys.K811Q2Order2Class7.class_excluded_7
theorem actual_Rop_tc : JonesRec.Ore.Check.K811.Rop.coeff 0 ≠ 0 := by
  rw [JonesRec.Ore.Check.K811.coeff_Rop]
  apply ιZx_ne_zero
  exact polyOfList_ne_zero (k := 184) (by decide +kernel)
theorem actual_no_Rop_right_factor_order1 (hfact : SysFacts c sourceRows) :
    ∀ Y G : Dg (2 : ℚ), ExactOrd G 1 → JonesRec.Ore.Check.K811.Rop ≠ Y * G := by
  refine no_rightFactor_of_system_with_class_exclusions c h (by norm_num [c]) (by decide +kernel) (by decide +kernel)
    JonesRec.Ore.Check.K811.Rop sourceRows ?_ ?_ actual_Rop_tc source_coverage hfact actual_all_classes_excluded
  · intro i _
    exact JonesRec.Ore.Check.K811.coeff_Rop i
  · exact JonesRec.Ore.Check.K811.Rop_exactOrd
end JonesRec.Ore.Sys.K811Q2Order2
#print axioms JonesRec.Ore.Sys.K811Q2Order2.actual_all_classes_excluded
#print axioms JonesRec.Ore.Sys.K811Q2Order2.actual_Rop_tc
#print axioms JonesRec.Ore.Sys.K811Q2Order2.actual_no_Rop_right_factor_order1
