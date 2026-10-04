import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame14
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points015_015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx16 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx16
abbrev VV16 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV16
theorem xpos15 : xx15 * gg = xx16 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos15
theorem vpos15 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx15).getD l 0) VV15 = VV16 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos15
theorem shape16 : Shape LL.length VV16 := by
  rw [← vpos15]
  exact shape_mulL (shape_compL kk nn LL _) shape15
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos15
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos15
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape16
