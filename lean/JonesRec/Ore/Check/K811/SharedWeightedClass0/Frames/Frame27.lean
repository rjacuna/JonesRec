import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame26
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points027_027
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx28 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx28
abbrev VV28 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV28
theorem xpos27 : xx27 * gg = xx28 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos27
theorem vpos27 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx27).getD l 0) VV27 = VV28 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos27
theorem shape28 : Shape LL.length VV28 := by
  rw [← vpos27]
  exact shape_mulL (shape_compL kk nn LL _) shape27
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos27
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos27
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape28
