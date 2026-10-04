import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame31
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points032_032
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx33 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx33
abbrev VV33 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV33
theorem xpos32 : xx32 * gg = xx33 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos32
theorem vpos32 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx32).getD l 0) VV32 = VV33 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos32
theorem shape33 : Shape LL.length VV33 := by
  rw [← vpos32]
  exact shape_mulL (shape_compL kk nn LL _) shape32
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos32
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos32
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape33
