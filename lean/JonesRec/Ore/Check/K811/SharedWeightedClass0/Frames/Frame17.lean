import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame16
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points017_017
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx18 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx18
abbrev VV18 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV18
theorem xpos17 : xx17 * gg = xx18 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos17
theorem vpos17 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx17).getD l 0) VV17 = VV18 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos17
theorem shape18 : Shape LL.length VV18 := by
  rw [← vpos17]
  exact shape_mulL (shape_compL kk nn LL _) shape17
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos17
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos17
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape18
