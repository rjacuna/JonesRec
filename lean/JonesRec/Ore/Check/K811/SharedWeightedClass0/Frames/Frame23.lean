import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame22
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points023_023
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx24 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx24
abbrev VV24 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV24
theorem xpos23 : xx23 * gg = xx24 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos23
theorem vpos23 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx23).getD l 0) VV23 = VV24 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos23
theorem shape24 : Shape LL.length VV24 := by
  rw [← vpos23]
  exact shape_mulL (shape_compL kk nn LL _) shape23
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos23
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos23
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape24
