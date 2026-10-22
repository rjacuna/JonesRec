import JonesRec.SkeinUV.MorseWord

/-! Checked compilation of the emitted mixed-colour Morse instruction stream.
This file constructs native TL maps; it does not identify the rational spatial
curve with its projection, or assert that unproved sparse kernels implement
those maps. The geometric and sparse-coordinate boundaries remain explicit.
-/
namespace JonesRec.SkeinUV.Morse
open JonesRec.TLC

inductive Event where
  | cup (position : ℕ)
  | cap (position : ℕ)
  | crossing (position : ℕ) (positive : Bool)
  | block (position count : ℕ)
  deriving DecidableEq, Repr

def Event.reverse : Event → Event
  | .cup p => .cap p
  | .cap p => .cup p
  | .crossing p s => .crossing p s
  | .block p n => .block p n

@[simp] theorem Event.reverse_reverse (e : Event) : e.reverse.reverse=e := by cases e <;> rfl

def reverseEvents (events : List Event) := events.reverse.map Event.reverse

@[simp] theorem reverseEvents_reverse (events : List Event) : reverseEvents (reverseEvents events)=events := by
  simp [reverseEvents,List.map_reverse,List.map_map,Function.comp_def]

/-- An elementary event with an explicit decomposition of its boundary. -/
inductive Action where
  | cup (left right : List ℕ)
  | cap (left right : List ℕ)
  | crossing (left : List ℕ) (a b : ℕ) (right : List ℕ) (positive : Bool)
  deriving DecidableEq

namespace Action

def input : Action → List ℕ
  | .cup l r => l++r
  | .cap l r => l++(1::1::r)
  | .crossing l a b r _ => l++a::b::r

def output : Action → List ℕ
  | .cup l r => l++(1::1::r)
  | .cap l r => l++r
  | .crossing l a b r _ => l++b::a::r

def event : Action → Event
  | .cup l _ => .cup l.length
  | .cap l _ => .cap l.length
  | .crossing l _ _ _ s => .crossing (l.length+1) s

def reverse : Action → Action
  | .cup l r => .cap l r
  | .cap l r => .cup l r
  | .crossing l a b r s => .crossing l b a r s

@[simp] theorem reverse_input (a : Action) : a.reverse.input = a.output := by cases a <;> rfl
@[simp] theorem reverse_output (a : Action) : a.reverse.output = a.input := by cases a <;> rfl
@[simp] theorem reverse_event (a : Action) : a.reverse.event = a.event.reverse := by cases a <;> rfl

/-- The native primitive is constructed, never supplied as a correctness field. -/
def code (a : Action) : Code a.input.sum a.output.sum := by
  cases a with
  | cup l r =>
    exact .seq (.cup (l++r).sum l.sum (by simp))
      (.cast (by simp only [output,List.sum_append,List.sum_cons,List.sum_nil]; omega))
  | cap l r =>
    exact .seq (.cast (by simp only [input,List.sum_append,List.sum_cons,List.sum_nil]; omega))
      (.cap (l++r).sum l.sum (by simp))
  | crossing l a b r sign =>
    exact .seq (.crossing (l++a::b::r).sum l.sum a b sign
      (by simp only [List.sum_append,List.sum_cons]; omega))
      (.cast (by simp only [output,List.sum_append,List.sum_cons]; omega))

end Action

structure Step (before : List ℕ) (e : Event) where
  action : Action
  input_eq : action.input=before
  event_eq : action.event=e

namespace Step

def after {before : List ℕ} {e : Event} (step : Step before e) := step.action.output

def code {before : List ℕ} {e : Event} (step : Step before e) : Code before.sum step.after.sum :=
  .seq (.cast (congrArg List.sum step.input_eq.symm)) step.action.code

end Step

/-- Check boundary identity and source event identity after constructing a
candidate from the actual tuple slices. These are executable data checks. -/
def accept (before : List ℕ) (e : Event) (a : Action) : Option (Step before e) :=
  if h : a.input=before ∧ a.event=e then some ⟨a,h.1,h.2⟩ else none

def decode (before : List ℕ) (e : Event) : Option (Step before e) :=
  match e with
  | .cup p => if p ≤ before.length then accept before (.cup p) (.cup (before.take p) (before.drop p)) else none
  | .cap p =>
    match before.drop p with
    | 1::1::rest => accept before (.cap p) (.cap (before.take p) rest)
    | _ => none
  | .crossing k sign =>
    if k=0 then none else
    match before.drop (k-1) with
    | a::b::rest => accept before (.crossing k sign) (.crossing (before.take (k-1)) a b rest sign)
    | _ => none
  | .block _ _ => none

/-- A compiled word carries successful decoding at every event boundary. -/
inductive Program : List ℕ → List Event → List ℕ → Type where
  | nil (colors : List ℕ) : Program colors [] colors
  | cons {before after : List ℕ} {event : Event} {rest : List Event}
      (step : Step before event) (accepted : decode before event = some step)
      (tail : Program step.after rest after) : Program before (event::rest) after

namespace Program

def code {before after : List ℕ} {events : List Event} : Program before events after → Code before.sum after.sum
  | .nil colors => .id colors.sum
  | .cons step _ tail => .seq step.code tail.code

end Program

def compile : (before : List ℕ) → (events : List Event) → Option (Σ after, Program before events after)
  | before, [] => some ⟨before,.nil before⟩
  | before, event::rest =>
    match hstep : decode before event with
    | none => none
    | some step =>
      match compile step.after rest with
      | none => none
      | some ⟨after,tail⟩ => some ⟨after,.cons step hstep tail⟩

/-- Guarded color evolution, independent of native TL interpretation. -/
def boundaries : List ℕ → List Event → Option (List ℕ)
  | colors, [] => some colors
  | colors, event::rest => (decode colors event).bind fun step => boundaries step.after rest

theorem Program.boundaries {before after : List ℕ} {events : List Event}
    (p : Program before events after) : boundaries before events=some after := by
  induction p with
  | nil => rfl
  | cons step accepted tail ih =>
    change (decode _ _).bind _ = _
    rw [accepted]
    exact ih

/-- A successful compiler run constructs a native map with exactly the
checked initial/final cable boundaries. -/
noncomputable def native {K : Type*} [Field K] (T : TLCat K) (A : K)
    {before after : List ℕ} {events : List Event} (p : Program before events after) :
    T.Hom before.sum after.sum := p.code.eval T A

structure Cut where
  left : List Event
  position : ℕ
  count : ℕ
  right : List Event
  deriving DecidableEq

def cut : List Event → Option Cut
  | [] => none
  | .block p n::rest => some ⟨[],p,n,rest⟩
  | e::rest => (cut rest).map fun c => {c with left := e::c.left}

theorem cut_reconstruct (events : List Event) (c : Cut) (h : cut events=some c) :
    events=c.left++(.block c.position c.count)::c.right := by
  induction events generalizing c with
  | nil => simp [cut] at h
  | cons e rest ih =>
    cases e with
    | block p n => simp only [cut,Option.some.injEq] at h; subst c; rfl
    | cup p =>
      simp only [cut,Option.map_eq_some_iff] at h
      obtain ⟨c',hc',rfl⟩ := h
      simp [ih c' hc']
    | cap p =>
      simp only [cut,Option.map_eq_some_iff] at h
      obtain ⟨c',hc',rfl⟩ := h
      simp [ih c' hc']
    | crossing p sign =>
      simp only [cut,Option.map_eq_some_iff] at h
      obtain ⟨c',hc',rfl⟩ := h
      simp [ih c' hc']

/-- Concrete native pieces from the two checked halves. The right half is
compiled in exactly the reversed traversal used by run.py and resident.py. -/
structure Pieces (initial : List ℕ) (events : List Event) where
  split : Cut
  source_cut : cut events=some split
  boundary : List ℕ
  left : Program initial split.left boundary
  right : Program initial (reverseEvents split.right) boundary
  position_positive : 1 ≤ split.position
  count_positive : 1 ≤ split.count
  block_fits : split.position+split.count ≤ boundary.length

def compilePieces (initial : List ℕ) (events : List Event) : Option (Pieces initial events) :=
  match hcut : cut events with
  | none => none
  | some split => do
    let left ← compile initial split.left
    let right ← compile initial (reverseEvents split.right)
    if h : left.1=right.1 ∧ 1 ≤ split.position ∧ 1 ≤ split.count ∧
        split.position+split.count ≤ left.1.length then
      some ⟨split,hcut,left.1,left.2,h.1.symm ▸ right.2,
        h.2.1,h.2.2.1,h.2.2.2⟩
    else none

/-- Extract the constructed native pieces from kernel-checked acceptance.
No native morphism or equality is supplied by the caller. -/
def checkedPieces (initial : List ℕ) (events : List Event)
    (accepted : (compilePieces initial events).isSome = true) : Pieces initial events :=
  (compilePieces initial events).get accepted

namespace Pieces
noncomputable section
variable {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (A : K)
variable {initial : List ℕ} {events : List Event} (p : Pieces initial events)

def prefixMap : T.Hom initial.sum p.boundary.sum := native T A p.left

def exterior : T.Hom p.boundary.sum initial.sum := D.dag (native T A p.right)

/-- The exterior is the reversal of the right-half native word, with signs
unchanged. This conclusion is derived from the primitive TL dagger laws. -/
theorem exterior_eq_reverse : p.exterior T D A = p.right.code.reverse.eval T A := by
  exact (Code.eval_reverse T D A p.right.code).symm

def closed : T.End initial.sum := T.comp (p.exterior T D A) (p.prefixMap T A)

theorem closed_eq_compiled : p.closed T D A =
    (Code.seq p.left.code p.right.code.reverse).eval T A := by
  rw [closed,exterior_eq_reverse]
  rfl

/-- Both contractions terminate at exactly the same ordered cable colors. -/
theorem common_boundary : boundaries initial p.split.left=some p.boundary ∧
    boundaries initial (reverseEvents p.split.right)=some p.boundary :=
  ⟨p.left.boundaries,p.right.boundaries⟩

end
end Pieces

end JonesRec.SkeinUV.Morse
#print axioms JonesRec.SkeinUV.Morse.cut_reconstruct
#print axioms JonesRec.SkeinUV.Morse.Program.boundaries
#print axioms JonesRec.SkeinUV.Morse.Pieces.common_boundary
#print axioms JonesRec.SkeinUV.Morse.Pieces.exterior_eq_reverse
#print axioms JonesRec.SkeinUV.Morse.Pieces.closed_eq_compiled
