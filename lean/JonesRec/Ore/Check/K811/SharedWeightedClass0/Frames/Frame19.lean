import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame18
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points019_019
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx20 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx20
abbrev VV20 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV20
theorem xpos19 : xx19 * gg = xx20 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos19
theorem vpos19 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx19).getD l 0) VV19 = VV20 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos19
theorem shape20 : Shape LL.length VV20 := by
  rw [← vpos19]
  exact shape_mulL (shape_compL kk nn LL _) shape19
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos19
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos19
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape20
