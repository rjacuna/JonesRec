import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame39
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points040_040
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx41 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx41
abbrev VV41 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV41
theorem xpos40 : xx40 * gg = xx41 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos40
theorem vpos40 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx40).getD l 0) VV40 = VV41 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos40
theorem shape41 : Shape LL.length VV41 := by
  rw [← vpos40]
  exact shape_mulL (shape_compL kk nn LL _) shape40
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos40
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos40
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape41
