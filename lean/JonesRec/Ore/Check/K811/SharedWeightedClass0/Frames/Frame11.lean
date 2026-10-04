import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame10
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points011_011
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx12 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx12
abbrev VV12 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV12
theorem xpos11 : xx11 * gg = xx12 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos11
theorem vpos11 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx11).getD l 0) VV11 = VV12 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos11
theorem shape12 : Shape LL.length VV12 := by
  rw [← vpos11]
  exact shape_mulL (shape_compL kk nn LL _) shape11
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos11
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos11
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape12
