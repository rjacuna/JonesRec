import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame13
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points014_014
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx15 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx15
abbrev VV15 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV15
theorem xpos14 : xx14 * gg = xx15 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos14
theorem vpos14 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx14).getD l 0) VV14 = VV15 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos14
theorem shape15 : Shape LL.length VV15 := by
  rw [← vpos14]
  exact shape_mulL (shape_compL kk nn LL _) shape14
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos14
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos14
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape15
