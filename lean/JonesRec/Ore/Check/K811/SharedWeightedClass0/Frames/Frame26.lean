import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frames.Frame25
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points026_026
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev xx27 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class5.xx27
abbrev VV27 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class5.VV27
theorem xpos26 : xx26 * gg = xx27 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.xpos26
theorem vpos26 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx26).getD l 0) VV26 = VV27 := by exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos26
theorem shape27 : Shape LL.length VV27 := by
  rw [← vpos26]
  exact shape_mulL (shape_compL kk nn LL _) shape26
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.xpos26
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.vpos26
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shape27
