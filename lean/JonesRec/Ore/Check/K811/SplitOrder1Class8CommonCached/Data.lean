import JonesRec.Ore.Check.K811.SplitOrder1Class8CommonCached.Prelude
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Data
import JonesRec.Ore.Sys.SourceReductionRows
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1Class8
open JonesRec.Ore.Native
theorem source_reduction : redLists ww.p sourceRows nn = reducedRows := by
  exact JonesRec.Ore.Sys.K811Q2Order1Class0.source_reduction
#print axioms source_reduction
theorem cached_rv : ∀ l ≤ nn, ∀ y : ZMod ww.p, rvOf reducedRows l y = rv l y := by
  rw [← source_reduction]
  exact rvOf_redLists sourceRows nn
end JonesRec.Ore.Sys.K811Q2Order1Class8
#print axioms JonesRec.Ore.Sys.K811Q2Order1Class8.cached_rv
