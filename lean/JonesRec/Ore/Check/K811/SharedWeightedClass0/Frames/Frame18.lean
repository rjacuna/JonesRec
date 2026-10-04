import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame17
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points018_018
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx19 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx19
abbrev VV19 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV19
theorem xpos18 : xx18 * gg = xx19 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos18
theorem vpos18 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx18).getD l 0) VV18 = VV19 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos18
theorem shape19 : Shape LL.length VV19 := by
  rw [← vpos18]
  exact shape_mulL (shape_compL kk nn LL _) shape18
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos18
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos18
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape19
