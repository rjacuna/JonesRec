import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame09
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points010_010
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx11 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx11
abbrev VV11 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV11
theorem xpos10 : xx10 * gg = xx11 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos10
theorem vpos10 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx10).getD l 0) VV10 = VV11 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos10
theorem shape11 : Shape LL.length VV11 := by
  rw [← vpos10]
  exact shape_mulL (shape_compL kk nn LL _) shape10
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos10
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos10
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape11
