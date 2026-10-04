import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame11
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points012_012
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx13 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx13
abbrev VV13 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV13
theorem xpos12 : xx12 * gg = xx13 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos12
theorem vpos12 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx12).getD l 0) VV12 = VV13 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos12
theorem shape13 : Shape LL.length VV13 := by
  rw [← vpos12]
  exact shape_mulL (shape_compL kk nn LL _) shape12
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos12
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos12
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape13
