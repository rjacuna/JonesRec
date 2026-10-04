import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame40
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points041_041
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx42 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx42
abbrev VV42 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV42
theorem xpos41 : xx41 * gg = xx42 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos41
theorem vpos41 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx41).getD l 0) VV41 = VV42 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos41
theorem shape42 : Shape LL.length VV42 := by
  rw [← vpos41]
  exact shape_mulL (shape_compL kk nn LL _) shape41
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos41
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos41
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape42
