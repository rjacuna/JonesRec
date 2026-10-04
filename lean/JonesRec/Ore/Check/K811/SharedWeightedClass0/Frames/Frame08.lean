import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame07
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points008_008
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx9 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx9
abbrev VV9 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV9
theorem xpos8 : xx8 * gg = xx9 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos8
theorem vpos8 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx8).getD l 0) VV8 = VV9 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos8
theorem shape9 : Shape LL.length VV9 := by
  rw [← vpos8]
  exact shape_mulL (shape_compL kk nn LL _) shape8
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos8
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos8
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape9
