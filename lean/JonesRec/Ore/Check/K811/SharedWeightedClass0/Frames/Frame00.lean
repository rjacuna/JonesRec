import JonesRec.Ore.Check.K811.SharedWeightedClass0.Prelude
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points000_000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx0 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx0
abbrev VV0 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV0
abbrev xx1 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx1
abbrev VV1 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV1
theorem xpos0 : xx0 * gg = xx1 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos0
theorem vpos0 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx0).getD l 0) VV0 = VV1 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos0
theorem shape0 : Shape LL.length VV0 := by exact shape_idL LL.length
theorem shape1 : Shape LL.length VV1 := by
  rw [← vpos0]
  exact shape_mulL (shape_compL kk nn LL _) shape0
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape1
