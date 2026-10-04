import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame34
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points035_035
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx36 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx36
abbrev VV36 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV36
theorem xpos35 : xx35 * gg = xx36 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos35
theorem vpos35 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx35).getD l 0) VV35 = VV36 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos35
theorem shape36 : Shape LL.length VV36 := by
  rw [← vpos35]
  exact shape_mulL (shape_compL kk nn LL _) shape35
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos35
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos35
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape36
