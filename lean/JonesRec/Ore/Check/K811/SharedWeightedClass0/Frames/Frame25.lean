import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame24
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points025_025
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx26 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx26
abbrev VV26 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV26
theorem xpos25 : xx25 * gg = xx26 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos25
theorem vpos25 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx25).getD l 0) VV25 = VV26 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos25
theorem shape26 : Shape LL.length VV26 := by
  rw [← vpos25]
  exact shape_mulL (shape_compL kk nn LL _) shape25
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos25
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos25
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape26
