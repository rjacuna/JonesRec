import JonesRec.SkeinUV.AffineBoundaryBudget
import JonesRec.SkeinUV.AffineFusionTransport
import JonesRec.SkeinUV.FusionLayout
import JonesRec.SkeinUV.FusionPathSchedule

namespace JonesRec.SkeinUV.FusionLayout
variable {C : Type*}
def firstChannel (block : List (C × C)) (terminal : C) : C :=
  (block.headD (terminal,terminal)).2

def shifted (block : List (C × C)) (terminal : C) : List (C × C) :=
  match block with
  | [] => []
  | (c,_)::rest => (c,firstChannel rest terminal)::shifted rest terminal

@[simp] theorem shifted_first (block : List (C × C)) (terminal : C) :
    (shifted block terminal).map Prod.fst=block.map Prod.fst := by
  induction block with
  | nil => rfl
  | cons p rest ih => cases p; simp [shifted,ih]

@[simp] theorem shifted_channels (p : C × C) (block : List (C × C)) (terminal : C) :
    (shifted (p::block) terminal).map Prod.snd=block.map Prod.snd++[terminal] := by
  induction block generalizing p with
  | nil => cases p; rfl
  | cons q rest ih =>
    cases p; cases q
    simp only [shifted,List.map_cons,firstChannel,List.headD_cons]
    exact congrArg (List.cons _) (ih _)

@[simp] theorem shifted_length (block : List (C × C)) (terminal : C) :
    (shifted block terminal).length=block.length := by
  have h := congrArg List.length (shifted_first block terminal)
  simpa only [List.length_map] using h

@[simp] theorem shifted_oldChannels (block : List (C × C)) (terminal : C) :
    FusionRecursion.oldChannels (firstChannel block terminal) (shifted block terminal)=block.map Prod.snd := by
  induction block with
  | nil => rfl
  | cons p rest ih =>
    cases p
    simpa only [shifted,firstChannel,List.headD_cons,List.map_cons,FusionRecursion.oldChannels] using congrArg (List.cons _) ih

@[simp] theorem shifted_lastRoot (block : List (C × C)) (terminal : C) :
    FusionRecursion.lastRoot (firstChannel block terminal) (shifted block terminal)=terminal := by
  induction block with
  | nil => rfl
  | cons p rest ih => cases p; simpa [shifted,FusionRecursion.lastRoot] using ih

end JonesRec.SkeinUV.FusionLayout

namespace JonesRec.SkeinUV.Producer.Affine
open FusionLayout
noncomputable section

theorem Chain.split_known {x z : Label} {cs ds ns ms : List Label} (hlen : cs.length=ns.length)
    (h : Chain x (cs++ds) (ns++ms) z) : ∃ y, Chain x cs ns y ∧ Chain y ds ms z := by
  induction cs generalizing x ns with
  | nil =>
    have hn : ns=[] := by simpa using hlen.symm
    subst ns
    exact ⟨x,.nil x,h⟩
  | cons c cs ih =>
    cases ns with
    | nil => simp at hlen
    | cons n ns =>
      cases h with
      | cons ha ht =>
        obtain ⟨y,hp,hq⟩ := ih (by simpa using hlen) ht
        exact ⟨y,.cons ha hp,hq⟩

theorem Chain.getLastD {x z : Label} {cs ns : List Label} (h : Chain x cs ns z) :
    ns.getLastD x=z := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.getLastD_cons] using ih

/-- Extract the old comb seen by all fusion stages directly from the full
serial output invariant, not from a supplied fusion trace. -/
theorem layout_spine (root : Label) (s : FusionLayout Label)
    (valid : Valid root s.colors s.state) :
    ∃ u, Chain s.first (s.pre.map Prod.fst) (s.pre.map Prod.snd) u ∧
      admissible u s.blockFirst (firstChannel s.block s.terminal)=true ∧
      Chain (firstChannel s.block s.terminal)
        ((shifted s.block s.terminal).map Prod.fst)
        ((shifted s.block s.terminal).map Prod.snd) s.terminal ∧
      Chain s.terminal (s.suffix.map Prod.fst) (s.suffix.map Prod.snd) root := by
  cases valid with
  | cons firstNonnegative path =>
    have hp : Chain s.first (s.pre.map Prod.fst++s.blockFirst::(s.block.map Prod.fst++s.suffix.map Prod.fst))
        (s.pre.map Prod.snd++(s.block.map Prod.snd++s.terminal::s.suffix.map Prod.snd)) root := by
      simpa only [FusionLayout.state,List.append_assoc] using path
    obtain ⟨u,hpre,hrest⟩ := hp.split_known (cs := s.pre.map Prod.fst) (ns := s.pre.map Prod.snd) (by simp)
    have hlen : (s.blockFirst::s.block.map Prod.fst).length=(s.block.map Prod.snd++[s.terminal]).length := by simp
    have hr : Chain u ((s.blockFirst::s.block.map Prod.fst)++s.suffix.map Prod.fst)
        ((s.block.map Prod.snd++[s.terminal])++s.suffix.map Prod.snd) root := by
      simpa [List.append_assoc] using hrest
    obtain ⟨t,hblock,hsuffix⟩ := hr.split_known hlen
    have ht : t=s.terminal := by
      have terminal {x t : Label} {cs ns : List Label} (last : Label)
          (h : Chain x cs (ns++[last]) t) : t=last := by
        induction ns generalizing x cs with
        | nil => cases h with | cons _ tail => cases tail; rfl
        | cons n ns ih => cases h with | cons _ tail => exact ih tail
      exact terminal _ hblock
    subst t
    cases hs : s.block with
    | nil =>
      simp only [hs,List.map_nil,List.nil_append,List.append_nil] at hblock
      cases hblock with
      | cons hj tail =>
        exact ⟨u,hpre,hj,by simp [hs,shifted,firstChannel]; exact .nil _,hsuffix⟩
    | cons edge rest =>
      rcases edge with ⟨c,i⟩
      simp only [hs,List.map_cons,List.cons_append] at hblock
      cases hblock with
      | cons hj tail =>
        refine ⟨u,hpre,by simpa [hs,firstChannel] using hj,?_,hsuffix⟩
        simpa only [hs,shifted_first,shifted_channels,firstChannel,List.headD_cons,List.map_cons] using tail

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.layout_spine
