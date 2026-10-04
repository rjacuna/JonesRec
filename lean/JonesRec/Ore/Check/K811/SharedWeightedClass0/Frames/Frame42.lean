import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame41
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points042_042
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx43 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx43
abbrev VV43 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV43
theorem xpos42 : xx42 * gg = xx43 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos42
theorem vpos42 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx42).getD l 0) VV42 = VV43 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos42
theorem shape43 : Shape LL.length VV43 := by
  rw [← vpos42]
  exact shape_mulL (shape_compL kk nn LL _) shape42
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos42
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos42
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape43
