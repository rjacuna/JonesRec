import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame01
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points002_002
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx3 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx3
abbrev VV3 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV3
theorem xpos2 : xx2 * gg = xx3 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos2
theorem vpos2 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx2).getD l 0) VV2 = VV3 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos2
theorem shape3 : Shape LL.length VV3 := by
  rw [← vpos2]
  exact shape_mulL (shape_compL kk nn LL _) shape2
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape3
