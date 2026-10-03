import JonesRec.Ore.Check.K811.SplitOrder1Class1Rows.Prelude
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1Class1
theorem source_row_10 : (sourceRows 10).map (Int.cast : ℤ → ZMod ww.p) = reducedRows.getD 10 [] := by decide +kernel
end JonesRec.Ore.Sys.K811Q2Order1Class1
#print axioms JonesRec.Ore.Sys.K811Q2Order1Class1.source_row_10
