import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame03
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points004_004
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx5 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx5
abbrev VV5 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV5
theorem xpos4 : xx4 * gg = xx5 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos4
theorem vpos4 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx4).getD l 0) VV4 = VV5 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos4
theorem shape5 : Shape LL.length VV5 := by
  rw [← vpos4]
  exact shape_mulL (shape_compL kk nn LL _) shape4
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos4
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos4
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape5
