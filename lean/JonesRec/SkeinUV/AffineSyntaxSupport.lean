import JonesRec.SkeinUV.AffineSerialQuerySupport
import JonesRec.SkeinUV.AffineFusionNonnegative

namespace JonesRec.SkeinUV.Producer.Affine
open FusionLayout FuseLocal
noncomputable section

private def zeroValues : Syntax.Query Label → ℚ := fun _ => 0
private def scalarZeros : Scalars Label ℚ := Syntax.evalScalars (RingHom.id ℚ) zeroValues (Syntax.scalars Label)

private theorem syntax_row_valid (event : Morse.Event) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (allowed : eventAllowed colors event=true)
    (row : List Label × Syntax.Expr Label)
    (member : row∈Syntax.serialRows geometry (Syntax.scalars Label) colors state event) :
    Valid root (Producer.nextColors geometry colors event) row.1 := by

  have hs := Syntax.serialRows_eval (RingHom.id ℚ) zeroValues geometry (Syntax.scalars Label) colors state event
  have he : (row.1,row.2.eval (RingHom.id ℚ) zeroValues)∈Producer.serialRows geometry scalarZeros colors state event := by
    unfold scalarZeros
    rw [← hs]
    exact List.mem_map.mpr ⟨row,member,rfl⟩
  exact row_preserves scalarZeros event valid allowed he

/-- The complete serial circuit inherits valid states and supported scalar
queries from the literal initial state, with no intermediate trace premise. -/
theorem serial_syntax_support (events : List Morse.Event) {cs finish : List Label}
    {root : Label} (accepted : boundary cs events=some finish)
    (paths : Paths Label (Syntax.Expr Label))
    (hp : ∀ row∈paths, Valid root cs row.1 ∧ ExpressionSupported row.2) :
    ∀ row∈(Syntax.serial geometry (Syntax.scalars Label) cs events paths).2,
      Valid root finish row.1 ∧ ExpressionSupported row.2 := by
  induction events generalizing cs paths with
  | nil =>
    cases Option.some.inj accepted
    exact hp
  | cons e es ih =>
    change (if eventAllowed cs e then boundary (Producer.nextColors geometry cs e) es else none)=some finish at accepted
    by_cases ha : eventAllowed cs e=true
    · rw [if_pos ha] at accepted
      apply ih accepted
      intro row hr
      obtain ⟨old,ho,dest,hd,rfl⟩ := (by simpa only [Syntax.expand,List.mem_flatMap,List.mem_map] using hr)
      exact ⟨syntax_row_valid e (hp old ho).1 ha dest hd,
        (hp old ho).2,serial_row_query_support e (hp old ho).1 ha dest hd⟩
    · simp [ha] at accepted

private theorem syntaxStages_flatMap (fallback : Label) (block : List Label) (outside : Key Label)
    (stages : List ℕ) (xs : List α) (f : α → Paths Label (Syntax.Expr Label)) :
    Syntax.fusionStages geometry (Syntax.scalars Label) fallback block outside stages (xs.flatMap f)=
      xs.flatMap (fun x => Syntax.fusionStages geometry (Syntax.scalars Label) fallback block outside stages (f x)) := by
  induction stages generalizing xs f with
  | nil => rfl
  | cons n ns ih =>
    simpa only [Syntax.fusionStages,Syntax.expand,List.flatMap_assoc] using
      ih xs (fun x => Syntax.expand (Syntax.fusionRow geometry (Syntax.scalars Label) fallback block outside n) (f x))

/-- Induction through every actual in-place fusion stage. Its source tuple,
old comb, and new current channel determine each scalar's four faces. -/
theorem fusion_syntax_support (fallback u b y finish : Label) (steps : List (Label × Label))
    (before done : List Label) (outside : Key Label) (coefficient : Syntax.Expr Label)
    (hlen : before.length=done.length+1)
    (hu : outside.1.getLastD fallback=u)
    (hz : outside.2.headD fallback=FusionRecursion.lastRoot y steps)
    (hb : (if done.length=0 then before.headD fallback else done.getD (done.length-1) fallback)=b)
    (join : admissible u b y=true)
    (spine : Chain y (steps.map Prod.fst) (steps.map Prod.snd) finish)
    (hcoeff : ExpressionSupported coefficient) :
    ∀ row∈Syntax.fusionStages geometry (Syntax.scalars Label) fallback
      (before++steps.map Prod.fst) outside (List.range' done.length steps.length)
      [(done++FusionRecursion.oldChannels y steps,coefficient)], ExpressionSupported row.2 := by
  induction steps generalizing before done b y coefficient with
  | nil =>
    intro row hr
    simp only [List.length_nil,List.range'_zero,Syntax.fusionStages,List.mem_singleton] at hr
    subst row
    exact hcoeff
  | cons edge rest ih =>
    rcases edge with ⟨c,z⟩
    cases spine with
    | cons hc tail =>
      simp only [List.length_cons,List.range'_succ,Syntax.fusionStages,Syntax.expand,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.map_cons,FusionRecursion.oldChannels]
      rw [Syntax.fusionRow,FusionRecursion.cursor_parameters fallback u b y c z before done rest outside hlen hu hz hb]
      simp only [List.map_map,Function.comp_def]
      simp_rw [FusionRecursion.cursor_replace]
      rw [List.map_eq_flatMap (l := geometry.candidates b c u z)
        (f := fun e => ((done++[e])++FusionRecursion.oldChannels z rest,
          coefficient*(Syntax.scalars Label).recouple u b y c z e))]
      rw [syntaxStages_flatMap]
      intro row hr
      obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨hbc,huz⟩ := candidate_admissible b c u z e he
      have hnext : admissible u e z=true := by
        rw [← admissible_comm e u z]
        exact admissible_rotate u z e huz
      have hnew : ExpressionSupported (coefficient*(Syntax.scalars Label).recouple u b y c z e) :=
        ⟨hcoeff,join,admissible_rotate _ _ _ (admissible_rotate _ _ _ hc),huz,hbc⟩
      have hn : (before++[c]).length=(done++[e]).length+1 := by simp [hlen]
      have hprev : (if (done++[e]).length=0 then (before++[c]).headD fallback
          else (done++[e]).getD ((done++[e]).length-1) fallback)=e := by simp
      apply ih e z (before++[c]) (done++[e]) _ hn (by simpa [FusionRecursion.lastRoot] using hz) hprev hnext tail hnew row
      simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] using hr

/-- Group packing and every fusion-stage query are supported directly by the
serial output's admissible tree. -/
theorem fuse_syntax_support (root : Label) (cs ns : List Label) (position count : ℕ)
    (valid : Valid root cs ns) (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length)
    (coefficient : Syntax.Expr Label) (hcoeff : ExpressionSupported coefficient)
    (row : List Label × Syntax.Expr Label)
    (member : row∈Syntax.fuse geometry (Syntax.scalars Label) cs position count [(ns,coefficient)]) :
    ExpressionSupported row.2 := by
  have hlen : ns.length+1=cs.length := by
    cases valid with
    | empty => simp at shape; omega
    | cons _ chain => simpa using congrArg Nat.succ chain.length.symm
  obtain ⟨s,hcs,hns,hpos,hcount⟩ := FusionLayout.exists_of_lengths cs ns position count shape.1 shape.2.1 shape.2.2 hlen
  have hv : Valid root s.colors s.state := by simpa [hcs,hns] using valid
  obtain ⟨u,hpre,hjoin,hspine,_⟩ := layout_spine root s hv
  rw [← hcs,← hns,← hpos,← hcount] at member
  simp only [Syntax.fuse,List.flatMap_cons,List.flatMap_nil,List.append_nil,FusionLayout.split_state,
    FusionLayout.head_color,FusionLayout.block_slice,List.mem_map] at member
  simp only [FusionLayout.size,Nat.add_sub_cancel] at member
  obtain ⟨next,hnxt,rfl⟩ := member
  have hs := fusion_syntax_support s.first u s.blockFirst (firstChannel s.block s.terminal) s.terminal
    (shifted s.block s.terminal) [s.blockFirst] []
    (s.pre.map Prod.snd,s.terminal::s.suffix.map Prod.snd) coefficient
    (by simp) hpre.getLastD (by simp) (by simp) hjoin hspine hcoeff
  apply hs next
  simpa only [List.length_nil,List.nil_append,shifted_first,shifted_length,shifted_oldChannels,
    List.singleton_append,List.range_eq_range'] using hnxt

private theorem fuse_frontier_syntax_support (root : Label) (cs : List Label) (position count : ℕ)
    (paths : Paths Label (Syntax.Expr Label))
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length)
    (hpaths : ∀ row∈paths, Valid root cs row.1 ∧ ExpressionSupported row.2)
    (row : List Label × Syntax.Expr Label)
    (hr : row∈Syntax.fuse geometry (Syntax.scalars Label) cs position count paths) :
    ExpressionSupported row.2 := by
  obtain ⟨old,ho,dest,hd,rfl⟩ := (by simpa only [Syntax.fuse,List.mem_flatMap,List.mem_map] using hr)
  apply fuse_syntax_support root cs old.1 position count (hpaths old ho).1 shape old.2 (hpaths old ho).2
  simpa only [Syntax.fuse,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] using
    (show ∃ d∈Syntax.fusionStages geometry (Syntax.scalars Label) (cs.headD geometry.zero)
      ((cs.drop position).take count) (split (position-1) (count-1) old.1).1
      (List.range (count-1)) [((split (position-1) (count-1) old.1).2,old.2)],
      (join ((split (position-1) (count-1) old.1).1,d.1),d.2)=
        (join ((split (position-1) (count-1) old.1).1,dest.1),dest.2) from ⟨dest,hd,rfl⟩)

private theorem fuse_syntax_nonnegative (root : Label) (cs : List Label) (position count : ℕ)
    (paths : Paths Label (Syntax.Expr Label))
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length)
    (hpaths : ∀ row∈paths, Valid root cs row.1)
    (row : List Label × Syntax.Expr Label)
    (hr : row∈Syntax.fuse geometry (Syntax.scalars Label) cs position count paths) :
    ∀ l∈row.1, l.LexNonnegative := by
  have hs := Syntax.fuse_eval (RingHom.id ℚ) zeroValues geometry (Syntax.scalars Label) cs position count paths
  have hm : (row.1,row.2.eval (RingHom.id ℚ) zeroValues)∈
      Producer.fuse geometry scalarZeros cs position count (Syntax.evalPaths (RingHom.id ℚ) zeroValues paths) := by
    unfold scalarZeros
    rw [hs]
    exact List.mem_map.mpr ⟨row,hr,rfl⟩
  apply fuse_frontier_nonnegative scalarZeros root cs position count _ _ shape _ hm
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact hpaths s hs

private theorem getD_nonnegative (cs : List Label) (n : ℕ) (fallback : Label)
    (hc : ∀ x∈cs, x.LexNonnegative) (hf : fallback.LexNonnegative) :
    (cs.getD n fallback).LexNonnegative := by
  by_cases hn : n<cs.length
  · rw [List.getD_eq_getElem cs fallback hn]
    exact hc _ (List.getElem_mem hn)
  · rw [List.getD_eq_default cs fallback (by omega)]
    exact hf

private theorem boundary_nonnegative (cs finish : List Label) (events : List Morse.Event)
    (hc : ∀ x∈cs, x.LexNonnegative) (hb : boundary cs events=some finish) :
    ∀ x∈finish, x.LexNonnegative := by
  induction events generalizing cs with
  | nil => cases Option.some.inj hb; exact hc
  | cons e es ih =>
    change (if eventAllowed cs e then boundary (Producer.nextColors geometry cs e) es else none)=some finish at hb
    split at hb
    · apply ih _ _ hb
      have hz : geometry.zero.LexNonnegative := by norm_num [geometry,Label.LexNonnegative,Label.constant]
      have ho : geometry.one.LexNonnegative := by norm_num [geometry,Label.LexNonnegative,Label.constant]
      intro x hx
      cases e <;> simp only [Producer.nextColors,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      all_goals first
        | rcases hx with (hx | rfl | rfl) | hx
          · exact hc x (List.mem_of_mem_take hx)
          · exact ho
          · exact ho
          · exact hc x (List.mem_of_mem_drop hx)
        | rcases hx with (hx | rfl | rfl) | hx
          · exact hc x (List.mem_of_mem_take hx)
          · exact getD_nonnegative _ _ _ hc hz
          · exact getD_nonnegative _ _ _ hc hz
          · exact hc x (List.mem_of_mem_drop hx)
        | rcases hx with hx | hx
          · exact hc x (List.mem_of_mem_take hx)
          · exact hc x (List.mem_of_mem_drop hx)
        | exact hc x hx
    · contradiction

private theorem syntax_boundary (cs finish : List Label) (events : List Morse.Event)
    (paths : Paths Label (Syntax.Expr Label)) (hb : boundary cs events=some finish) :
    (Syntax.serial geometry (Syntax.scalars Label) cs events paths).1=finish := by
  induction events generalizing cs paths with
  | nil => exact Option.some.inj hb
  | cons e es ih =>
    change (if eventAllowed cs e then boundary (Producer.nextColors geometry cs e) es else none)=some finish at hb
    split at hb
    · exact ih _ _ hb
    · contradiction

/-- Every atom in every complete emitted column is supported, derived from
accepted boundary programs and the actual initial state. -/
theorem columns_syntax_support (left right : List Morse.Event) (cs : List Label)
    (hl : boundary [colour,colour] left=some cs)
    (hr : boundary [colour,colour] right=some cs)
    (position count moments : ℕ) (framing : ℤ)
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length) :
    ∀ e∈Syntax.columns geometry (Syntax.scalars Label) [colour,colour] left right root position count framing moments,
      ExpressionSupported e := by
  let sl := Syntax.serial geometry (Syntax.scalars Label) [colour,colour] left [([root],1)]
  let sr := Syntax.serial geometry (Syntax.scalars Label) [colour,colour] right [([root],1)]
  have hinit : ∀ row∈([([root],1)] : Paths Label (Syntax.Expr Label)),
      Valid root [colour,colour] row.1 ∧ ExpressionSupported row.2 := by
    intro row hr
    simp only [List.mem_singleton] at hr
    subst row
    exact ⟨initial_support,trivial⟩
  have hsl := serial_syntax_support left hl _ hinit
  have hsr := serial_syntax_support right hr _ hinit
  have hcl := syntax_boundary _ _ left [([root],1)] hl
  have hcr := syntax_boundary _ _ right [([root],1)] hr
  have hcs := boundary_nonnegative _ _ left (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> norm_num [colour,Label.LexNonnegative]) hl
  intro e he
  simp only [Syntax.columns,hcl,hcr,List.mem_map] at he
  obtain ⟨power,_,rfl⟩ := he
  apply supported_sum
  intro term ht
  obtain ⟨l,hl',r,hr',rfl⟩ := (by
    simpa only [List.mem_flatMap,List.mem_map] using ht)
  split
  · have hle := fuse_frontier_syntax_support root cs position count sl.2 shape hsl l hl'
    have hre := fuse_frontier_syntax_support root cs position count sr.2 shape hsr r hr'
    have hln := fuse_syntax_nonnegative root cs position count sl.2 shape (fun row h => (hsl row h).1) l hl'
    have hb : (Syntax.blockChannel geometry cs l.1 position count).LexNonnegative := by
      unfold Syntax.blockChannel
      split_ifs
      · exact getD_nonnegative _ _ _ hcs (by norm_num [geometry,Label.LexNonnegative,Label.constant])
      · exact getD_nonnegative _ _ _ hln (by norm_num [geometry,Label.LexNonnegative,Label.constant])
    exact ⟨⟨⟨⟨hle,hre⟩,trivial⟩,hb⟩,trivial⟩
  · trivial

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.serial_syntax_support
#print axioms JonesRec.SkeinUV.Producer.Affine.fuse_syntax_support

#print axioms JonesRec.SkeinUV.Producer.Affine.columns_syntax_support
