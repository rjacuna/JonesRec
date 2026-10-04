import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame38
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points039_039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx40 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx40
abbrev VV40 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV40
theorem xpos39 : xx39 * gg = xx40 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos39
theorem vpos39 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx39).getD l 0) VV39 = VV40 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos39
theorem shape40 : Shape LL.length VV40 := by
  rw [← vpos39]
  exact shape_mulL (shape_compL kk nn LL _) shape39
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos39
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos39
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape40
