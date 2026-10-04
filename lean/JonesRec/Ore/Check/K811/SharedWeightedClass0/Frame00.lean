import JonesRec.Ore.Check.K811.SharedWeightedClass0.System
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Points000_000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
noncomputable abbrev sharedRV : ℕ → ZMod w0.p → ZMod w0.p := fun l y => hornerZ (sourceRows l) y
/-- Typed reuse checks the actual source bank, exterior order, modulus and point. -/
theorem shared_first_frame :
  mulL (subsL c.k c.n).length
    (compL (c.k-1) c.n (subsL c.k c.n)
      fun l => (lvec c.n sharedRV (invZ w0.p) (w0.x0 : ZMod w0.p)).getD l 0)
    JonesRec.Ore.Sys.K811Q2Order3Class5.VV0 =
      JonesRec.Ore.Sys.K811Q2Order3Class5.VV1 := by
  exact JonesRec.Ore.Sys.K811Q2Order3Class5.vpos0
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.shared_first_frame
