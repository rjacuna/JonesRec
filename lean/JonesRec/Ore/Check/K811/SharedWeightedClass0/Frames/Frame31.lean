import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame30
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points031_031
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx32 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx32
abbrev VV32 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV32
theorem xpos31 : xx31 * gg = xx32 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos31
theorem vpos31 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx31).getD l 0) VV31 = VV32 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos31
theorem shape32 : Shape LL.length VV32 := by
  rw [← vpos31]
  exact shape_mulL (shape_compL kk nn LL _) shape31
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos31
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos31
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape32
