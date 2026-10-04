import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame04
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points005_005
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx6 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx6
abbrev VV6 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV6
theorem xpos5 : xx5 * gg = xx6 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos5
theorem vpos5 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx5).getD l 0) VV5 = VV6 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos5
theorem shape6 : Shape LL.length VV6 := by
  rw [← vpos5]
  exact shape_mulL (shape_compL kk nn LL _) shape5
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos5
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos5
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape6
