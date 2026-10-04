import JonesRec.Ore.Check.K811.SharedWeightedClass0.Frame00
import JonesRec.Ore.Check.K811.SplitOrder3Class5CommonCached.Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class0
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
noncomputable abbrev rv := sharedRV
abbrev ww := w0
abbrev kk := c.k-1
abbrev nn := c.n
abbrev LL := subsL (kk+1) nn
abbrev gg : ZMod ww.p := (c.g : ℤ)
abbrev numv := ww.numv
abbrev denv := ww.denv
abbrev DD := DvOf ww.p c.g c.orbits (List.replicate c.orbits.length 0)
abbrev iv := invZ ww.p
abbrev Di := iv (DD (ww.x0 : ZMod ww.p))
abbrev ee := orbEL gg ww.d
abbrev reducedRows := JonesRec.Ore.Sys.K811Q2Order3Class5.reducedRows
/-- Reuse checks the complete actual source bank and field, not just prime metadata. -/
theorem cached_rv : ∀ l ≤ nn, ∀ y : ZMod ww.p, rvOf reducedRows l y = rv l y := by
  exact JonesRec.Ore.Sys.K811Q2Order3Class5.cached_rv
end JonesRec.Ore.Sys.K811Q2Order3Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.cached_rv
