import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame02
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points003_003
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx4 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx4
abbrev VV4 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV4
theorem xpos3 : xx3 * gg = xx4 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos3
theorem vpos3 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx3).getD l 0) VV3 = VV4 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos3
theorem shape4 : Shape LL.length VV4 := by
  rw [← vpos3]
  exact shape_mulL (shape_compL kk nn LL _) shape3
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos3
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos3
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape4
