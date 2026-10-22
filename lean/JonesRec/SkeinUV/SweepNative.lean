import JonesRec.SkeinUV.SweepReconstruction

namespace JonesRec.SkeinUV.Morse

/-- Every explicit local boundary decomposition is accepted by the existing
Morse decoder. This is not an alternative decoder. -/
theorem decode_action (a : Action) :
    decode a.input a.event=some (⟨a,rfl,rfl⟩ : Step a.input a.event) := by
  cases a with
  | cup l r =>
    simp [decode,Action.input,Action.event,accept]
  | cap l r =>
    simp [decode,Action.input,Action.event,accept]
  | crossing l a b r sign =>
    simp [decode,Action.input,Action.event,accept]

 theorem boundaries_action (a : Action) : boundaries a.input [a.event]=some a.output := by
  change (decode a.input a.event).bind (fun step => boundaries step.after [])=some a.output
  rw [decode_action]
  rfl

 theorem boundaries_append (colors : List ℕ) (left right : List Event) :
    boundaries colors (left++right)=(boundaries colors left).bind (fun c => boundaries c right) := by
  induction left generalizing colors with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append,boundaries]
    cases h : decode colors e with
    | none => simp
    | some step => simpa using ih step.after

 theorem compile_of_boundaries (before after : List ℕ) (events : List Event)
    (h : boundaries before events=some after) :
    ∃ p : Program before events after, compile before events=some ⟨after,p⟩ := by
  induction events generalizing before with
  | nil =>
    simp only [boundaries,Option.some.injEq] at h
    subst after
    exact ⟨.nil before,rfl⟩
  | cons e es ih =>
    cases hd : decode before e with
    | none => simp [boundaries,hd] at h
    | some step =>
      have ht : boundaries step.after es=some after := by simpa [boundaries,hd] using h
      obtain ⟨p,hp⟩ := ih step.after ht
      refine ⟨.cons step hd p,?_⟩
      unfold compile
      split
      · rename_i hh
        rw [hd] at hh
        contradiction
      · rename_i st hh
        have he : st=step := Option.some.inj (hh.symm.trans hd)
        subst st
        rw [hp]
end JonesRec.SkeinUV.Morse

namespace JonesRec.SkeinUV.Projection
open SweepWindow

 def unitColors {n : ℕ} (edges : List (Fin n)) : List ℕ := edges.map (fun _ => 1)

 theorem SweepStep.typed_boundaries {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    {before after : List (Fin n)} {word : List Morse.Event}
    (step : SweepStep segments w before after word) :
    Morse.boundaries (unitColors before) word=some (unitColors after) := by
  cases step with
  | cup l r hk hl hr ho =>
    simpa [Morse.Action.input,Morse.Action.event,Morse.Action.output,unitColors,List.map_append,List.map_cons]
      using Morse.boundaries_action (.cup (unitColors l) (unitColors r))
  | cup_rev l r hk hl hr ho =>
    simpa [Morse.Action.input,Morse.Action.event,Morse.Action.output,unitColors,List.map_append,List.map_cons]
      using Morse.boundaries_action (.cup (unitColors l) (unitColors r))
  | cap l r hk =>
    simpa [Morse.Action.input,Morse.Action.event,Morse.Action.output,unitColors,List.map_append,List.map_cons]
      using Morse.boundaries_action (.cap (unitColors l) (unitColors r))
  | cap_rev l r hk =>
    simpa [Morse.Action.input,Morse.Action.event,Morse.Action.output,unitColors,List.map_append,List.map_cons]
      using Morse.boundaries_action (.cap (unitColors l) (unitColors r))
  | crossing l r hk =>
    simpa [Morse.Action.input,Morse.Action.event,Morse.Action.output,unitColors,List.map_append,List.map_cons]
      using Morse.boundaries_action (.crossing (unitColors l) 1 1 (unitColors r)
        (overFirst (segments w.first) (segments w.second) w.height))
  | crossing_rev l r hk =>
    simpa [Morse.Action.input,Morse.Action.event,Morse.Action.output,unitColors,List.map_append,List.map_cons]
      using Morse.boundaries_action (.crossing (unitColors l) 1 1 (unitColors r)
        (overFirst (segments w.second) (segments w.first) w.height))
  | vertex l r hk => simp [unitColors,Morse.boundaries]

 theorem SweepRun.typed_boundaries {n : ℕ} {segments : Fin n → Segment}
    {windows : List (SweepWindow n)} {before after : List (Fin n)} {word : List Morse.Event}
    (run : SweepRun segments windows before after word) :
    Morse.boundaries (unitColors before) word=some (unitColors after) := by
  induction run with
  | nil => rfl
  | cons step rest ih =>
    rw [Morse.boundaries_append,step.typed_boundaries]
    exact ih

namespace SweepDiagram
variable {n : ℕ}

/-- Executable exact compiler from the geometric event windows. The sweep
induction proves it agrees with the incremental list-update semantics. -/
def compileMorse (d : SweepDiagram n) : List Morse.Event :=
  d.windows.flatMap (geometricEmission d.segments)

/-- The emitted word is a complete geometric Morse presentation and is
accepted by the repository's existing native Morse compiler. -/
theorem compileMorse_correct (d : SweepDiagram n) (v : d.Valid) :
    SweepRun d.segments d.windows d.boundary d.boundary d.compileMorse ∧
    MorseRealization d d.compileMorse ∧
    ∃ p : Morse.Program [1,1] d.compileMorse [1,1],
      Morse.compile [1,1] d.compileMorse=some ⟨[1,1],p⟩ := by
  obtain ⟨word,run,hreal⟩ := valid_diagram_morse_realization d v
  have heq : word=d.compileMorse := hreal.geometric_word
  subst word
  refine ⟨run,hreal,?_⟩
  apply Morse.compile_of_boundaries
  simpa [unitColors,boundary] using run.typed_boundaries

end SweepDiagram
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.SweepDiagram.compileMorse_correct
