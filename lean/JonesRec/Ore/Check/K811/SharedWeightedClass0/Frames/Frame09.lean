import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame08
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points009_009
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx10 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx10
abbrev VV10 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV10
theorem xpos9 : xx9 * gg = xx10 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos9
theorem vpos9 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx9).getD l 0) VV9 = VV10 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos9
theorem shape10 : Shape LL.length VV10 := by
  rw [← vpos9]
  exact shape_mulL (shape_compL kk nn LL _) shape9
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos9
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos9
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape10
