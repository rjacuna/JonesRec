import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame42
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points043_043
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx44 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx44
abbrev VV44 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV44
theorem xpos43 : xx43 * gg = xx44 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos43
theorem vpos43 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx43).getD l 0) VV43 = VV44 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos43
theorem shape44 : Shape LL.length VV44 := by
  rw [← vpos43]
  exact shape_mulL (shape_compL kk nn LL _) shape43
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos43
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos43
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape44
