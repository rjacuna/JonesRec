import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame36
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points037_037
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx38 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx38
abbrev VV38 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV38
theorem xpos37 : xx37 * gg = xx38 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos37
theorem vpos37 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx37).getD l 0) VV37 = VV38 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos37
theorem shape38 : Shape LL.length VV38 := by
  rw [← vpos37]
  exact shape_mulL (shape_compL kk nn LL _) shape37
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos37
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos37
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape38
