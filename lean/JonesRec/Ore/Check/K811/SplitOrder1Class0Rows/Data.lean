import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row00
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row01
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row02
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row03
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row04
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row05
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row06
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row07
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row08
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row09
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row10
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row11
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row12
import JonesRec.Ore.Check.K811.SplitOrder1Class0Rows.Row13
import JonesRec.Ore.Sys.SourceReductionRows
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1Class0
open JonesRec.Ore.Native
theorem source_reduction : redLists ww.p sourceRows nn = reducedRows := by
  apply redLists_eq_of_rows sourceRows reducedRows
  · exact row_cache_size
  · intro i hi
    have hb : i < 14 := by change i ≤ 13 at hi; omega
    have h : ∀ j : Fin 14, (sourceRows j.val).map (Int.cast : ℤ → ZMod ww.p) = reducedRows.getD j.val [] := by
      intro j
      fin_cases j
      · exact source_row_0
      · exact source_row_1
      · exact source_row_2
      · exact source_row_3
      · exact source_row_4
      · exact source_row_5
      · exact source_row_6
      · exact source_row_7
      · exact source_row_8
      · exact source_row_9
      · exact source_row_10
      · exact source_row_11
      · exact source_row_12
      · exact source_row_13
    exact h ⟨i,hb⟩
#print axioms source_reduction
theorem cached_rv : ∀ l ≤ nn, ∀ y : ZMod ww.p, rvOf reducedRows l y = rv l y := by
  rw [← source_reduction]
  exact rvOf_redLists sourceRows nn
end JonesRec.Ore.Sys.K811Q2Order1Class0
#print axioms JonesRec.Ore.Sys.K811Q2Order1Class0.cached_rv
