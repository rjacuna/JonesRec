import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame20
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points021_021
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx22 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx22
abbrev VV22 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV22
theorem xpos21 : xx21 * gg = xx22 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos21
theorem vpos21 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx21).getD l 0) VV21 = VV22 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos21
theorem shape22 : Shape LL.length VV22 := by
  rw [← vpos21]
  exact shape_mulL (shape_compL kk nn LL _) shape21
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos21
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos21
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape22
