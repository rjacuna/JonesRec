import JonesRec.SkeinUV.SweepStep

/-! Operational semantics of the labelled polygon sweep. Constructors are
literal list updates, with the source's zero-based cup/cap and one-based
crossing positions. Ordinary vertices emit no instruction. -/
namespace JonesRec.SkeinUV.Projection
open SweepWindow

inductive SweepStep {n : ℕ} (segments : Fin n → Segment) (w : SweepWindow n) :
    List (Fin n) → List (Fin n) → List Morse.Event → Prop where
  | cup (left right : List (Fin n)) (hk : w.kind=.cup)
      (hl : ∀ i∈left, (lines segments i).at w.height<(lines segments w.first).at w.height)
      (hr : ∀ i∈right, (lines segments w.first).at w.height<(lines segments i).at w.height)
      (ho : (lines segments w.first).at w.upper<(lines segments w.second).at w.upper) :
      SweepStep segments w (left++right) (left++w.first::w.second::right) [.cup left.length]
  | cup_rev (left right : List (Fin n)) (hk : w.kind=.cup)
      (hl : ∀ i∈left, (lines segments i).at w.height<(lines segments w.second).at w.height)
      (hr : ∀ i∈right, (lines segments w.second).at w.height<(lines segments i).at w.height)
      (ho : (lines segments w.second).at w.upper<(lines segments w.first).at w.upper) :
      SweepStep segments w (left++right) (left++w.second::w.first::right) [.cup left.length]
  | cap (left right : List (Fin n)) (hk : w.kind=.cap) :
      SweepStep segments w (left++w.first::w.second::right) (left++right) [.cap left.length]
  | cap_rev (left right : List (Fin n)) (hk : w.kind=.cap) :
      SweepStep segments w (left++w.second::w.first::right) (left++right) [.cap left.length]
  | crossing (left right : List (Fin n)) (hk : w.kind=.crossing) :
      SweepStep segments w (left++w.first::w.second::right) (left++w.second::w.first::right)
        [.crossing (left.length+1) (overFirst (segments w.first) (segments w.second) w.height)]
  | crossing_rev (left right : List (Fin n)) (hk : w.kind=.crossing) :
      SweepStep segments w (left++w.second::w.first::right) (left++w.first::w.second::right)
        [.crossing (left.length+1) (overFirst (segments w.second) (segments w.first) w.height)]
  | vertex (left right : List (Fin n)) (hk : w.kind=.vertex) :
      SweepStep segments w (left++w.first::right) (left++w.second::right) []

 theorem SweepStep.frontier {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    {before after : List (Fin n)} {word : List Morse.Event}
    (step : SweepStep segments w before after word) (v : Valid segments w)
    (hf : FrontierAt segments before w.lower) : FrontierAt segments after w.upper := by
  cases step with
  | cup left right hk hl hr ho => exact cup_frontier v hk left right hf hl hr ho
  | cup_rev left right hk hl hr ho =>
    exact cup_frontier (v.swap (by simp [hk])) hk left right hf hl hr ho
  | cap left right hk => exact cap_frontier v hk left right hf
  | cap_rev left right hk => exact cap_frontier (v.swap (by simp [hk])) hk left right hf
  | crossing left right hk => exact crossing_frontier v hk left right hf
  | crossing_rev left right hk => exact crossing_frontier (v.swap (by simp [hk])) hk left right hf
  | vertex left right hk => exact vertex_frontier v hk left right hf

/-- The cup constructor really uses the runtime's count, rather than an
independently supplied position. -/
 theorem SweepStep.cup_count {n : ℕ} (segments : Fin n → Segment) (w : SweepWindow n)
    (left right : List (Fin n))
    (hl : ∀ i∈left, (lines segments i).at w.height<(lines segments w.first).at w.height)
    (hr : ∀ i∈right, (lines segments w.first).at w.height<(lines segments i).at w.height) :
    (left++right).countP (fun i => decide ((lines segments i).at w.height<
      (lines segments w.first).at w.height))=left.length :=
  cup_position_count (lines segments) left right _ _ hl hr

 theorem valid_has_step {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (before : List (Fin n)) (hf : FrontierAt segments before w.lower) :
    ∃ after word, SweepStep segments w before after word := by
  have bd := v.active_boundary
  cases hk : w.kind with
  | cup =>
    have hout (i : Fin n) (hi : i∈before) : i≠w.first ∧ i≠w.second := by
      have hi' := (hf.2.1 i).mp hi
      constructor
      · intro he; subst i; simpa [hk] using bd.1.mp hi'
      · intro he; subst i; simpa [hk] using bd.2.1.mp hi'
    have hat : before.Pairwise (fun i j => (lines segments i).at w.height<(lines segments j).at w.height) := by
      apply ordered_across (lines segments) w.lower w.height before v.lower_lt hf.2.2
      intro i hi j hj hn z hz0 hz1
      exact v.free_other i j hn (Or.inl (hout i hi)) z ⟨hz0.le,le_trans hz1 v.upper_gt.le⟩
        ((v.other_active i (hout i hi).1 (hout i hi).2 z ⟨hz0.le,le_trans hz1 v.upper_gt.le⟩).mp ((hf.2.1 i).mp hi))
        ((v.other_active j (hout j hj).1 (hout j hj).2 z ⟨hz0.le,le_trans hz1 v.upper_gt.le⟩).mp ((hf.2.1 j).mp hj))
    have hclear : ∀ i∈before, (lines segments i).at w.height≠(lines segments w.first).at w.height := by
      intro i hi
      exact v.vertex_clear i (hout i hi).1 (hout i hi).2
        ((v.other_active i (hout i hi).1 (hout i hi).2 _ ⟨v.lower_lt.le,v.upper_gt.le⟩).mp ((hf.2.1 i).mp hi))
    obtain ⟨left,right,hbefore,hl,hr⟩ := split_at_point (fun i => (lines segments i).at w.height)
      before ((lines segments w.first).at w.height) hat hclear
    subst before
    by_cases ho : (lines segments w.first).at w.upper<(lines segments w.second).at w.upper
    · exact ⟨_,_,SweepStep.cup left right hk hl hr ho⟩
    · have ha : activeAt (segments w.first) w.upper := by simpa [hk] using bd.2.2.1
      have hb : activeAt (segments w.second) w.upper := by simpa [hk] using bd.2.2.2
      have hne := v.above_free w.first w.second v.distinct ha hb w.upper ⟨v.upper_gt,le_rfl⟩
      have horev : (lines segments w.second).at w.upper<(lines segments w.first).at w.upper :=
        lt_of_le_of_ne (le_of_not_gt ho) hne.symm
      refine ⟨_,_,SweepStep.cup_rev left right hk ?_ ?_ horev⟩
      · simpa [← v.same_x] using hl
      · simpa [← v.same_x] using hr
  | cap =>
    have ha : activeAt (segments w.first) w.lower := by simpa [hk] using bd.1
    have hb : activeAt (segments w.second) w.lower := by simpa [hk] using bd.2.1
    obtain ⟨left,right,h|h⟩ := v.double_adjacent before hf ha hb
    · subst before; exact ⟨_,_,SweepStep.cap left right hk⟩
    · subst before; exact ⟨_,_,SweepStep.cap_rev left right hk⟩
  | crossing =>
    have ha : activeAt (segments w.first) w.lower := by simpa [hk] using bd.1
    have hb : activeAt (segments w.second) w.lower := by simpa [hk] using bd.2.1
    obtain ⟨left,right,h|h⟩ := v.double_adjacent before hf ha hb
    · subst before; exact ⟨_,_,SweepStep.crossing left right hk⟩
    · subst before; exact ⟨_,_,SweepStep.crossing_rev left right hk⟩
  | vertex =>
    have ha : w.first∈before := (hf.2.1 w.first).mpr (by simpa [hk] using bd.1)
    obtain ⟨left,right,h⟩ := List.mem_iff_append.mp ha
    subst before
    exact ⟨_,_,SweepStep.vertex left right hk⟩

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.valid_has_step
