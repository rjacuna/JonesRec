import JonesRec.Ore.Sys.Phi0Checkpoints
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row00
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row01
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row02
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row03
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row04
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row05
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row06
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row07
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row08
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row09
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row10
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row11
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02
open JonesRec.Ore.Native JonesRec.Ore.Sys
def prev : List (List (List ℚ)) := [JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row00.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row01.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row02.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row03.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row04.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row05.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row06.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row07.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row08.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row09.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row10.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State02Row11.row]
def next : List (List (List ℚ)) := [JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row00.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row01.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row02.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row03.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row04.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row05.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row06.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row07.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row08.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row09.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row10.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State03Row11.row]

theorem step_matrix : c0Step JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source02.cs prev = next := by
  apply c0Step_eq_of_rows _ _ _ _ _ _ (by decide +kernel)
  have h : ∀ i : Fin 12, c0Row JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source02.cs (prev.getD i.val []) = next.getD i.val [] := by
    intro i
    fin_cases i
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row00.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row01.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row02.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row03.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row04.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row05.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row06.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row07.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row08.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row09.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row10.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02Row11.row_step
  intro i hi
  exact h ⟨i, by change i < 12 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02
#print axioms JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02.step_matrix
