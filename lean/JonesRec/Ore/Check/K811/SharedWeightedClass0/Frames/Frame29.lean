import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame28
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points029_029
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx30 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx30
abbrev VV30 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV30
theorem xpos29 : xx29 * gg = xx30 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos29
theorem vpos29 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx29).getD l 0) VV29 = VV30 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos29
theorem shape30 : Shape LL.length VV30 := by
  rw [← vpos29]
  exact shape_mulL (shape_compL kk nn LL _) shape29
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos29
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos29
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape30
