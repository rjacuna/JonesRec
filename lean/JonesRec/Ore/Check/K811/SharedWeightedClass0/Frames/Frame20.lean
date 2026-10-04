import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame19
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points020_020
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx21 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx21
abbrev VV21 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV21
theorem xpos20 : xx20 * gg = xx21 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos20
theorem vpos20 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx20).getD l 0) VV20 = VV21 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos20
theorem shape21 : Shape LL.length VV21 := by
  rw [← vpos20]
  exact shape_mulL (shape_compL kk nn LL _) shape20
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos20
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos20
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape21
