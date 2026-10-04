import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame23
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points024_024
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx25 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx25
abbrev VV25 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV25
theorem xpos24 : xx24 * gg = xx25 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos24
theorem vpos24 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx24).getD l 0) VV24 = VV25 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos24
theorem shape25 : Shape LL.length VV25 := by
  rw [← vpos24]
  exact shape_mulL (shape_compL kk nn LL _) shape24
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos24
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos24
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape25
