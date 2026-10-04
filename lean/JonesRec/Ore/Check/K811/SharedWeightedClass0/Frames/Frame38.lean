import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame37
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points038_038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx39 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx39
abbrev VV39 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV39
theorem xpos38 : xx38 * gg = xx39 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos38
theorem vpos38 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx38).getD l 0) VV38 = VV39 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos38
theorem shape39 : Shape LL.length VV39 := by
  rw [← vpos38]
  exact shape_mulL (shape_compL kk nn LL _) shape38
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos38
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos38
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape39
