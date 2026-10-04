import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame33
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points034_034
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx35 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx35
abbrev VV35 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV35
theorem xpos34 : xx34 * gg = xx35 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos34
theorem vpos34 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx34).getD l 0) VV34 = VV35 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos34
theorem shape35 : Shape LL.length VV35 := by
  rw [← vpos34]
  exact shape_mulL (shape_compL kk nn LL _) shape34
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos34
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos34
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape35
