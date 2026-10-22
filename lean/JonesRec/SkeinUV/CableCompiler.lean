import JonesRec.SkeinUV.ColoredCap

/-! Production compiler accepting the same equal-color caps as serial_step.
Fundamental Morse steps retain their existing native implementation; a cap
of any cable color uses the reflected projected cable cup. -/
namespace JonesRec.SkeinUV.Morse.Cable
open JonesRec.TLC

inductive Action where
  | ordinary (action : Morse.Action)
  | cap (left : List ℕ) (color : ℕ) (right : List ℕ)
  deriving DecidableEq

namespace Action

def input : Action → List ℕ
  | .ordinary a => a.input
  | .cap l a r => l++a::a::r

def output : Action → List ℕ
  | .ordinary a => a.output
  | .cap l _ r => l++r

def event : Action → Event
  | .ordinary a => a.event
  | .cap l _ _ => .cap l.length

noncomputable def native {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : K)
    (action : Action) : T.Hom action.input.sum action.output.sum := by
  cases action with
  | ordinary a => exact a.code.eval T A
  | cap l a r =>
    exact T.comp (T.eqH (by simp [output,List.sum_append]))
      (T.comp (T.wrn r.sum (T.cableCap D a l.sum))
        (T.eqH (by simp [input,List.sum_append,List.sum_cons]; omega)))

/-- The general closure agrees with the established one-strand cap. -/
theorem native_cap_one {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : K)
    (left right : List ℕ) :
    (Action.cap left 1 right).native T D A=(Morse.Action.cap left right).code.eval T A := by
  simp only [native,T.cableCap_one]
  rw [T.wrn_cap' left.sum left.sum right.sum le_rfl]
  simp only [T.comp_assoc,T.eqH_comp_eqH]
  simp [Morse.Action.code,Morse.Action.input,Morse.Action.output,Morse.Code.eval,
    List.sum_append,List.sum_cons,T.comp_assoc]
  rw [← T.comp_assoc,T.eqH_cap,T.comp_assoc,T.eqH_comp_eqH]
  rfl

end Action

structure Step (before : List ℕ) (e : Event) where
  action : Action
  input_eq : action.input=before
  event_eq : action.event=e

namespace Step

def after {before : List ℕ} {e : Event} (st : Step before e) := st.action.output

noncomputable def native {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : K)
    {before : List ℕ} {e : Event} (st : Step before e) : T.Hom before.sum st.after.sum :=
  T.comp (st.action.native T D A) (T.eqH (congrArg List.sum st.input_eq.symm))

end Step

def accept (before : List ℕ) (e : Event) (a : Action) : Option (Step before e) :=
  if h : a.input=before ∧ a.event=e then some ⟨a,h.1,h.2⟩ else none

def decode (before : List ℕ) (e : Event) : Option (Step before e) := by
  cases e with
  | cap p =>
    exact match before.drop p with
      | a::b::rest => if a=b then accept before (.cap p) (.cap (before.take p) a rest) else none
      | _ => none
  | cup p =>
    exact (Morse.decode before (.cup p)).map fun st => ⟨.ordinary st.action,st.input_eq,st.event_eq⟩
  | crossing p sign =>
    exact (Morse.decode before (.crossing p sign)).map fun st => ⟨.ordinary st.action,st.input_eq,st.event_eq⟩
  | block p n => exact none

/-- No color is privileged: every equal adjacent pair is accepted. -/
theorem decode_cap_isSome (left right : List ℕ) (a : ℕ) :
    (decode (left++a::a::right) (.cap left.length)).isSome=true := by
  simp [decode,accept,Action.input,Action.event]

/-- Unequal colors remain rejected, exactly as in Python. -/
theorem decode_cap_mismatch (left right : List ℕ) (a b : ℕ) (h : a≠ b) :
    decode (left++a::b::right) (.cap left.length)=none := by
  simp [decode,h]

theorem decode_cap_after (left right : List ℕ) (a : ℕ)
    (st : Step (left++a::a::right) (.cap left.length))
    (h : decode (left++a::a::right) (.cap left.length)=some st) : st.after=left++right := by
  simp [decode,accept,Action.input,Action.event] at h
  subst st
  rfl

/-- Any full, equal-color slice has a compiled cap with its exact output. -/
theorem decode_cap_of_drop (before : List ℕ) (p a : ℕ) (right : List ℕ)
    (hd : before.drop p=a::a::right) : (decode before (.cap p)).isSome=true := by
  have hp : p≤before.length := by
    by_contra h
    have hz := List.drop_eq_nil_of_le (by omega : before.length≤p)
    rw [hd] at hz
    cases hz
  have he : before.take p++a::a::right=before := by
    rw [← hd,List.take_append_drop]
  simp [decode,hd,accept,Action.input,Action.event,he,List.length_take,Nat.min_eq_left hp]

inductive Program : List ℕ → List Event → List ℕ → Type where
  | nil (colors : List ℕ) : Program colors [] colors
  | cons {before after : List ℕ} {event : Event} {rest : List Event}
      (step : Step before event) (accepted : decode before event=some step)
      (tail : Program step.after rest after) : Program before (event::rest) after

def compile : (before : List ℕ) → (events : List Event) → Option (Σ after, Program before events after)
  | before, [] => some ⟨before,.nil before⟩
  | before, event::rest =>
    match hstep : decode before event with
    | none => none
    | some step =>
      match compile step.after rest with
      | none => none
      | some ⟨after,tail⟩ => some ⟨after,.cons step hstep tail⟩

noncomputable def Program.native {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : K)
    {before after : List ℕ} {events : List Event} : Program before events after → T.Hom before.sum after.sum
  | .nil colors => T.id colors.sum
  | .cons st _ tail => T.comp (tail.native T D A) (st.native T D A)

structure Pieces (initial : List ℕ) (events : List Event) where
  split : Cut
  source_cut : cut events=some split
  boundary : List ℕ
  left : Program initial split.left boundary
  right : Program initial (reverseEvents split.right) boundary
  position_positive : 1≤ split.position
  count_positive : 1≤ split.count
  block_fits : split.position+split.count≤ boundary.length

def compilePieces (initial : List ℕ) (events : List Event) : Option (Pieces initial events) :=
  match hcut : cut events with
  | none => none
  | some split => do
    let left ← compile initial split.left
    let right ← compile initial (reverseEvents split.right)
    if h : left.1=right.1 ∧ 1≤ split.position ∧ 1≤ split.count ∧ split.position+split.count≤ left.1.length then
      some ⟨split,hcut,left.1,left.2,h.1.symm ▸ right.2,h.2.1,h.2.2.1,h.2.2.2⟩
    else none

namespace Pieces
noncomputable section
variable {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : K)
variable {initial : List ℕ} {events : List Event} (p : Pieces initial events)

def prefixMap := p.left.native T D A
def exterior := D.dag (p.right.native T D A)
def closed := T.comp (p.exterior T D A) (p.prefixMap T D A)

end
end Pieces
end JonesRec.SkeinUV.Morse.Cable
#print axioms JonesRec.SkeinUV.Morse.Cable.decode_cap_isSome
#print axioms JonesRec.SkeinUV.Morse.Cable.decode_cap_after

#print axioms JonesRec.SkeinUV.Morse.Cable.Action.native_cap_one
