import JonesRec.SkeinUV.ProducerAffine
import JonesRec.SkeinUV.ProducerCable

/-! Source boundary admission constructs the complete native cable program.
In particular equal-colour caps need neither fundamental colours nor a
separately supplied intermediate boundary trace. -/
namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

private theorem cable_action_decodes (a : Morse.Cable.Action) :
    ∃ st : Morse.Cable.Step a.input a.event,
      Morse.Cable.decode a.input a.event=some st ∧ st.after=a.output := by
  cases a with
  | cap l c r =>
    simp [Morse.Cable.decode,Morse.Cable.accept,Morse.Cable.Action.input,
      Morse.Cable.Action.output,Morse.Cable.Action.event,Morse.Cable.Step.after]
  | ordinary a =>
    cases a <;>
      simp [Morse.Cable.decode,Morse.Cable.accept,Morse.decode,Morse.accept,
        Morse.Cable.Action.input,Morse.Cable.Action.output,Morse.Cable.Action.event,
        Morse.Action.input,Morse.Action.output,Morse.Action.event,Morse.Cable.Step.after]

/-- A structural source guard constructs one native action on mapped colours.
Only literal 1 must map to native 1; no injectivity premise is needed. -/
private theorem source_action (f : Label → ℕ) (hone : f (Label.constant 1)=1)
    (colors : List Label) (e : Morse.Event)
    (guard : (match e with
      | .crossing k _ => decide (1≤k ∧ k<colors.length)
      | .cup p => decide (p≤colors.length)
      | .cap p => decide (p+1<colors.length ∧
          colors.getD p (Label.constant 0)=colors.getD (p+1) (Label.constant 0))
      | .block _ _ => false)=true) :
    ∃ action : Morse.Cable.Action,
      action.input=colors.map f ∧ action.event=e ∧
      action.output=(Producer.nextColors geometry colors e).map f := by
  cases e with
  | block p n => simp at guard
  | cup p =>
    have hp := of_decide_eq_true guard
    refine ⟨.ordinary (.cup ((colors.map f).take p) ((colors.map f).drop p)),?_,?_,?_⟩
    · simp [Morse.Cable.Action.input,Morse.Action.input]
    · simp [Morse.Cable.Action.event,Morse.Action.event,Nat.min_eq_left hp]
    · simp [Morse.Cable.Action.output,Morse.Action.output,Producer.nextColors,geometry,hone]
  | crossing k sign =>
    obtain ⟨hk,hlen⟩ := of_decide_eq_true guard
    obtain ⟨a,b,rest,he⟩ : ∃ a b rest, colors.drop (k-1)=a::b::rest := by
      have hl : 2≤(colors.drop (k-1)).length := by simp only [List.length_drop]; omega
      cases hd : colors.drop (k-1) with
      | nil => simp [hd] at hl
      | cons a xs =>
        cases xs with
        | nil => simp [hd] at hl
        | cons b rest => exact ⟨a,b,rest,rfl⟩
    have hsplit : colors=colors.take (k-1)++a::b::rest := by rw [← he,List.take_append_drop]
    have hp : (colors.take (k-1)).length=k-1 := by simp only [List.length_take]; omega
    generalize hpre : colors.take (k-1)=pre at hsplit hp
    rw [hsplit]
    refine ⟨.ordinary (.crossing (pre.map f) (f a) (f b) (rest.map f) sign),?_,?_,?_⟩
    · simp [Morse.Cable.Action.input,Morse.Action.input]
    · simp only [Morse.Cable.Action.event,Morse.Action.event,List.length_map,hp]
      congr 1
      omega
    · have hk' : k=pre.length+1 := by omega
      rw [hk']
      simp [Morse.Cable.Action.output,Morse.Action.output,Producer.nextColors,
        List.getD_append_right,geometry,List.drop_append,
        show pre.length+1+1-pre.length=2 by omega,
        List.drop_eq_nil_of_le (show (pre.map f).length≤pre.length+1+1 by simp only [List.length_map]; omega)]
  | cap p =>
    obtain ⟨hlen,heq⟩ := of_decide_eq_true guard
    obtain ⟨a,b,rest,he⟩ : ∃ a b rest, colors.drop p=a::b::rest := by
      have hl : 2≤(colors.drop p).length := by simp only [List.length_drop]; omega
      cases hd : colors.drop p with
      | nil => simp [hd] at hl
      | cons a xs =>
        cases xs with
        | nil => simp [hd] at hl
        | cons b rest => exact ⟨a,b,rest,rfl⟩
    have hsplit : colors=colors.take p++a::b::rest := by rw [← he,List.take_append_drop]
    have hp : (colors.take p).length=p := by simp only [List.length_take]; omega
    generalize hpre : colors.take p=pre at hsplit hp
    have hab : a=b := by
      rw [hsplit] at heq
      simpa [← hp,List.getD_append_right] using heq
    subst b
    rw [hsplit]
    refine ⟨.cap (pre.map f) (f a) (rest.map f),?_,?_,?_⟩
    · simp [Morse.Cable.Action.input]
    · simp [Morse.Cable.Action.event,hp]
    · simp [Morse.Cable.Action.output,Producer.nextColors,← hp,List.drop_append]

/-- Every accepted affine boundary traversal produces the entire native
cable program on the specialized colours. This is a whole-list induction,
not an assumption of per-event native compilation. -/
theorem boundary_native (f : Label → ℕ) (hone : f (Label.constant 1)=1)
    (colors finish : List Label) (events : List Morse.Event)
    (accepted : boundary colors events=some finish) :
    ∃ program : Morse.Cable.Program (colors.map f) events (finish.map f),
      Morse.Cable.compile (colors.map f) events=some ⟨finish.map f,program⟩ := by
  induction events generalizing colors with
  | nil =>
    simp only [boundary,Option.some.injEq] at accepted
    subst finish
    exact ⟨.nil _,rfl⟩
  | cons e es ih =>
    let allowed := match e with
      | .crossing k _ => decide (1≤k ∧ k<colors.length)
      | .cup p => decide (p≤colors.length)
      | .cap p => decide (p+1<colors.length ∧
          colors.getD p (Label.constant 0)=colors.getD (p+1) (Label.constant 0))
      | .block _ _ => false
    change (if allowed then boundary (Producer.nextColors geometry colors e) es else none)=some finish at accepted
    by_cases hguard : allowed=true
    · rw [if_pos hguard] at accepted
      obtain ⟨action,ha,he,ho⟩ := source_action f hone colors e hguard
      subst e
      obtain ⟨st,hs,ht⟩ : ∃ st : Morse.Cable.Step (colors.map f) action.event,
          Morse.Cable.decode (colors.map f) action.event=some st ∧ st.after=action.output := by
        exact ha ▸ cable_action_decodes action
      have hafter : st.after=(Producer.nextColors geometry colors action.event).map f := ht.trans ho
      obtain ⟨tail,hc⟩ := ih _ accepted
      obtain ⟨tail,hc⟩ : ∃ tail : Morse.Cable.Program st.after es (finish.map f),
          Morse.Cable.compile st.after es=some ⟨finish.map f,tail⟩ := by
        exact hafter.symm ▸ (show ∃ tail : Morse.Cable.Program
          ((Producer.nextColors geometry colors action.event).map f) es (finish.map f),
          Morse.Cable.compile ((Producer.nextColors geometry colors action.event).map f) es=
            some ⟨finish.map f,tail⟩ from ⟨tail,hc⟩)
      refine ⟨.cons st hs tail,?_⟩
      unfold Morse.Cable.compile
      split
      · rename_i hz
        rw [hs] at hz
        contradiction
      · rename_i st' he
        have heq : st'=st := Option.some.inj (he.symm.trans hs)
        subst st'
        split
        · rename_i hz
          rw [hc] at hz
          contradiction
        · rename_i after' tail' hepair
          have hpair : (⟨after',tail'⟩ : Σ last, Morse.Cable.Program st.after es last)=
              ⟨finish.map f,tail⟩ := Option.some.inj (hepair.symm.trans hc)
          cases hpair
          rfl
    · simp [hguard] at accepted

/-- The two traversals and their common block boundary are all constructed
from the accepted original affine instruction list. Scalar tables do not
supply or alter the native programs. -/
theorem RawDiagram.native_compile (R : RawDiagram) (a root : Label)
    (bounds : BoundsTable) (table : Syntax.Query Label → Option RationalReplay.Wire.Certificate)
    (arithmetic : Syntax.Expr Label → Option RationalReplay.Wire.Fraction)
    (J : Certificate.Job Label) (accepted : R.compile a root bounds table arithmetic=some J)
    (f : Label → ℕ) (hone : f (Label.constant 1)=1) :
    (Morse.Cable.compilePieces ([a,a].map f) R.events).isSome=true := by
  unfold RawDiagram.compile at accepted
  obtain ⟨cut,hcut,hrest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨left,hl,hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨right,hr,hrest⟩ := Option.bind_eq_some_iff.mp hrest
  split at hrest
  · rename_i hg
    obtain ⟨he,hp,hn,hfit⟩ := hg
    subst right
    obtain ⟨lp,hlp⟩ := boundary_native f hone [a,a] left cut.left hl
    obtain ⟨rp,hrp⟩ := boundary_native f hone [a,a] left (Morse.reverseEvents cut.right) hr
    have hn' : cut.position+cut.count≤(left.map f).length := by simpa using hfit
    unfold Morse.Cable.compilePieces
    split
    · rename_i hz
      rw [hcut] at hz
      contradiction
    · rename_i split hs
      have he : split=cut := Option.some.inj (hs.symm.trans hcut)
      subst split
      rw [hlp]
      dsimp only [Bind.bind,Option.bind]
      rw [hrp]
      dsimp only [Bind.bind,Option.bind]
      simp only [show left.map f=left.map f ∧ 1≤cut.position ∧ 1≤cut.count ∧
        cut.position+cut.count≤(left.map f).length from ⟨rfl,hp,hn,hn'⟩,
        dif_pos,Option.isSome_some]
      simp
  · contradiction

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.boundary_native

#print axioms JonesRec.SkeinUV.Producer.Affine.RawDiagram.native_compile
