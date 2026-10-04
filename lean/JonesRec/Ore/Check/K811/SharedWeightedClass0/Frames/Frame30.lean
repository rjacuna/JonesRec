import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame29
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points030_030
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx31 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx31
abbrev VV31 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV31
theorem xpos30 : xx30 * gg = xx31 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos30
theorem vpos30 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx30).getD l 0) VV30 = VV31 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos30
theorem shape31 : Shape LL.length VV31 := by
  rw [← vpos30]
  exact shape_mulL (shape_compL kk nn LL _) shape30
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos30
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos30
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape31
