import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame05
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points006_006
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx7 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx7
abbrev VV7 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV7
theorem xpos6 : xx6 * gg = xx7 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos6
theorem vpos6 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx6).getD l 0) VV6 = VV7 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos6
theorem shape7 : Shape LL.length VV7 := by
  rw [← vpos6]
  exact shape_mulL (shape_compL kk nn LL _) shape6
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos6
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos6
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape7
