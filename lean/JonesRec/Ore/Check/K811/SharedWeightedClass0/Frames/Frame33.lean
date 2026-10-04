import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame32
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points033_033
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx34 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx34
abbrev VV34 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV34
theorem xpos33 : xx33 * gg = xx34 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos33
theorem vpos33 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx33).getD l 0) VV33 = VV34 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos33
theorem shape34 : Shape LL.length VV34 := by
  rw [← vpos33]
  exact shape_mulL (shape_compL kk nn LL _) shape33
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos33
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos33
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape34
