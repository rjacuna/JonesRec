import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame00
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points001_001
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx2 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx2
abbrev VV2 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV2
theorem xpos1 : xx1 * gg = xx2 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos1
theorem vpos1 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx1).getD l 0) VV1 = VV2 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos1
theorem shape2 : Shape LL.length VV2 := by
  rw [← vpos1]
  exact shape_mulL (shape_compL kk nn LL _) shape1
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos1
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape2
