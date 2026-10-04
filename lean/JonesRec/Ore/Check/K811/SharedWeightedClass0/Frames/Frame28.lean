import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame27
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points028_028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx29 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx29
abbrev VV29 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV29
theorem xpos28 : xx28 * gg = xx29 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos28
theorem vpos28 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx28).getD l 0) VV28 = VV29 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos28
theorem shape29 : Shape LL.length VV29 := by
  rw [← vpos28]
  exact shape_mulL (shape_compL kk nn LL _) shape28
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos28
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos28
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape29
