import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame12
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points013_013
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx14 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx14
abbrev VV14 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV14
theorem xpos13 : xx13 * gg = xx14 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos13
theorem vpos13 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx13).getD l 0) VV13 = VV14 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos13
theorem shape14 : Shape LL.length VV14 := by
  rw [← vpos13]
  exact shape_mulL (shape_compL kk nn LL _) shape13
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos13
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos13
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape14
