import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame06
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points007_007
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx8 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx8
abbrev VV8 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV8
theorem xpos7 : xx7 * gg = xx8 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos7
theorem vpos7 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx7).getD l 0) VV7 = VV8 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos7
theorem shape8 : Shape LL.length VV8 := by
  rw [← vpos7]
  exact shape_mulL (shape_compL kk nn LL _) shape7
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos7
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos7
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape8
