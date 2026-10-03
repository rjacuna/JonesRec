import JonesRec.Ore.Sys.Phi0Checkpoints
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row00
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row01
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row02
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row03
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row04
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row05
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row06
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row07
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row08
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row09
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row10
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row11
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00
open JonesRec.Ore.Native JonesRec.Ore.Sys
def prev : List (List (List ℚ)) := [JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row00.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row01.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row02.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row03.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row04.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row05.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row06.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row07.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row08.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row09.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row10.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State00Row11.row]
def next : List (List (List ℚ)) := [JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row00.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row01.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row02.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row03.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row04.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row05.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row06.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row07.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row08.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row09.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row10.row, JonesRec.Ore.Check.K811.RemainderR0.Matrix.State01Row11.row]

theorem step_matrix : c0Step JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00.cs prev = next := by
  apply c0Step_eq_of_rows _ _ _ _ _ _ (by decide +kernel)
  have h : ∀ i : Fin 12, c0Row JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00.cs (prev.getD i.val []) = next.getD i.val [] := by
    intro i
    fin_cases i
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row00.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row01.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row02.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row03.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row04.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row05.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row06.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row07.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row08.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row09.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row10.row_step
    · exact JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00Row11.row_step
  intro i hi
  exact h ⟨i, by change i < 12 at hi; exact hi⟩
end JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00
#print axioms JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00.step_matrix
