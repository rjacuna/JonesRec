import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame35
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points036_036
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx37 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx37
abbrev VV37 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV37
theorem xpos36 : xx36 * gg = xx37 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos36
theorem vpos36 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx36).getD l 0) VV36 = VV37 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos36
theorem shape37 : Shape LL.length VV37 := by
  rw [← vpos36]
  exact shape_mulL (shape_compL kk nn LL _) shape36
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos36
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos36
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape37
