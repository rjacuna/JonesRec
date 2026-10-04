import JonesRec.Ore.Sys.Phi0SemanticCheckpoint
import JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding
import JonesRec.Ore.Check.K811.RemainderR0.ActualSources00
import JonesRec.Ore.Check.K811.RemainderR0.ActualSources01
import JonesRec.Ore.Check.K811.RemainderR0.ActualSources02
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01
import JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.RemainderR0.ActualPrefix03
open JonesRec.Ore.Native JonesRec.Ore.Sys
open Polynomial JonesRec.Ore.DCurv
noncomputable abbrev rb := JonesRec.Ore.Check.K811.RemainderR0.ActualSources00.rb
def csOf : ℕ → List (List ℚ)
  | 0 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source00.cs
  | 1 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source01.cs
  | 2 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Source02.cs
  | _ => []
def stages : ℕ → List (List (List ℚ))
  | 0 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00.prev
  | 1 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01.prev
  | 2 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02.prev
  | 3 => JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02.next
  | _ => []
theorem initial_state : stages 0 = idP (R := ℚ) 12 := by decide +kernel
theorem all_steps : ∀ m < 3, c0Step JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 (csOf m) (stages m) = stages (m+1) := by
  intro m hm
  have h : ∀ m : Fin 3, c0Step JonesRec.Ore.Check.K811.RemainderR0.Source00.M 5 12 (csOf m.val) (stages m.val) = stages (m.val+1) := by
    intro m
    fin_cases m
    · simpa only [csOf, stages, JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00.next, JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01.prev] using JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step00.step_matrix
    · simpa only [csOf, stages, JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01.next, JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02.prev] using JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step01.step_matrix
    · simpa only [csOf, stages] using JonesRec.Ore.Check.K811.RemainderR0.Matrix.Step02.step_matrix
  exact h ⟨m, hm⟩
theorem all_sources : ∀ m < 3, ∀ i ≤ 12, phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M ((csOf m).getD i []) = Ideal.Quotient.mk _ ((rb i).comp (C ((2 : ℚ)^m) * X)) := by
  intro m hm
  have h : ∀ m : Fin 3, ∀ i ≤ 12, phiM JonesRec.Ore.Check.K811.RemainderR0.Source00.M ((csOf m.val).getD i []) = Ideal.Quotient.mk _ ((rb i).comp (C ((2 : ℚ)^m.val) * X)) := by
    intro m
    fin_cases m
    · simpa only [csOf, rb, JonesRec.Ore.Check.K811.RemainderR0.ActualSources00.rb] using JonesRec.Ore.Check.K811.RemainderR0.ActualSources00.all_sources
    · simpa only [csOf, rb, JonesRec.Ore.Check.K811.RemainderR0.ActualSources01.rb] using JonesRec.Ore.Check.K811.RemainderR0.ActualSources01.all_sources
    · simpa only [csOf, rb, JonesRec.Ore.Check.K811.RemainderR0.ActualSources02.rb] using JonesRec.Ore.Check.K811.RemainderR0.ActualSources02.all_sources
  exact h ⟨m, hm⟩
theorem actual_checkpoint : toMatQ JonesRec.Ore.Check.K811.RemainderR0.Source00.M 12 (stages 3) = (Phi0 rb 12 (2 : ℚ) 3).map (Ideal.Quotient.mk (Ideal.span {polyL JonesRec.Ore.Check.K811.RemainderR0.Source00.M})) :=
  actual_Phi0_of_checkpoints JonesRec.Ore.Check.K811.RemainderR0.OrbitBinding.cache_monic rb 12 2 3 csOf stages all_sources initial_state all_steps

end JonesRec.Ore.Check.K811.RemainderR0.ActualPrefix03
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualPrefix03.initial_state
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualPrefix03.all_steps
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualPrefix03.all_sources
#print axioms JonesRec.Ore.Check.K811.RemainderR0.ActualPrefix03.actual_checkpoint
