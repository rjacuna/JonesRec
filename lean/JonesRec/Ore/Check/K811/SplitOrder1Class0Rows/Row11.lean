import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Prelude
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1Class0
theorem source_row_11 : (sourceRows 11).map (Int.cast : ℤ → ZMod ww.p) = reducedRows.getD 11 [] := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order1Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order1Class0.source_row_11
