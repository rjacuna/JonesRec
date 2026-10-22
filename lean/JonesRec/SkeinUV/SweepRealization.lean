import JonesRec.SkeinUV.SweepInduction

/-! A geometric Morse presentation is read directly from intersections of
horizontal slices with the polygon, independently of the operational active
list. This file identifies the emitted word with that geometric presentation
and proves that its slabs cover the original spatial diagram. -/
namespace JonesRec.SkeinUV.Projection
open SweepWindow

instance (s : Segment) (z : ℚ) : Decidable (activeAt s z) := by
  unfold activeAt
  infer_instance

 def sliceEdges {n : ℕ} (segments : Fin n → Segment) (z : ℚ) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (activeAt (segments i) z))

 def geometricPosition {n : ℕ} (segments : Fin n → Segment) (w : SweepWindow n) : ℕ :=
  (sliceEdges segments w.lower).countP (fun i => decide
    ((lines segments i).at w.height<(lines segments w.first).at w.height))

 def geometricEmission {n : ℕ} (segments : Fin n → Segment) (w : SweepWindow n) : List Morse.Event :=
  match w.kind with
  | .cup => [.cup (geometricPosition segments w)]
  | .cap => [.cap (geometricPosition segments w)]
  | .vertex => []
  | .crossing => [.crossing (geometricPosition segments w+1)
      (if (lines segments w.first).at w.lower<(lines segments w.second).at w.lower then
        overFirst (segments w.first) (segments w.second) w.height
      else overFirst (segments w.second) (segments w.first) w.height)]

 theorem slice_perm {n : ℕ} (segments : Fin n → Segment) (z : ℚ) (active : List (Fin n))
    (hf : FrontierAt segments active z) : active.Perm (sliceEdges segments z) := by
  apply (List.perm_ext_iff_of_nodup hf.1 ((List.nodup_finRange n).filter _)).mpr
  intro i
  simp only [sliceEdges,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  exact hf.2.1 i

 theorem position_from_frontier {n : ℕ} (segments : Fin n → Segment) (w : SweepWindow n)
    (active : List (Fin n)) (hf : FrontierAt segments active w.lower) :
    geometricPosition segments w=active.countP (fun i => decide
      ((lines segments i).at w.height<(lines segments w.first).at w.height)) := by
  exact ((slice_perm segments w.lower active hf).countP_eq _).symm

private theorem outside_pair {α : Type*} (l r : List α) (a b i : α)
    (hn : (l++a::b::r).Nodup) (hi : i∈l++r) : i≠a ∧ i≠b := by
  obtain ⟨_,ht,hcross⟩ := List.nodup_append.mp hn
  rcases List.mem_append.mp hi with hi|hi
  · exact ⟨hcross i hi a (by simp),hcross i hi b (by simp)⟩
  · obtain ⟨ha,ht⟩ := List.nodup_cons.mp ht
    have hb := (List.nodup_cons.mp ht).1
    constructor
    · intro he; subst i; exact ha (by simp [hi])
    · intro he; subst i; exact hb hi

 theorem double_sides {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (left right : List (Fin n))
    (hf : FrontierAt segments (left++w.first::w.second::right) w.lower) :
    (∀ i∈left, (lines segments i).at w.height<(lines segments w.first).at w.height) ∧
    (∀ i∈right, (lines segments w.first).at w.height<(lines segments i).at w.height) := by
  have ho := v.limit_order _ hf
  obtain ⟨_,ht,hcross⟩ := List.pairwise_append.mp ho
  have hr := (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).1
  have clear (i : Fin n) (hi : i∈left++right) :
      (lines segments i).at w.height≠(lines segments w.first).at w.height := by
    have hneq := outside_pair left right w.first w.second i hf.1 hi
    exact v.vertex_clear i hneq.1 hneq.2
      ((v.other_active i hneq.1 hneq.2 _ ⟨v.lower_lt.le,v.upper_gt.le⟩).mp
        ((hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)))
  constructor
  · intro i hi
    exact lt_of_le_of_ne (hcross i hi w.first (by simp)) (clear i (by simp [hi]))
  · intro i hi
    have hh := hr i hi
    rw [← v.same_x] at hh
    exact lt_of_le_of_ne hh (clear i (by simp [hi])).symm

 theorem position_pair {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (left right : List (Fin n))
    (hf : FrontierAt segments (left++w.first::w.second::right) w.lower) :
    geometricPosition segments w=left.length := by
  rw [position_from_frontier segments w _ hf]
  obtain ⟨hl,hr⟩ := double_sides v left right hf
  have hc := cup_position_count (lines segments) left right w.height
    ((lines segments w.first).at w.height) hl hr
  simp only [List.countP_append,List.countP_cons,lt_self_iff_false,decide_false,
    Bool.false_eq_true,if_false,Nat.zero_add] at *
  simpa [← v.same_x] using hc

 theorem geometricEmission_swap {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (hk : w.kind≠.vertex) :
    geometricEmission segments w.swap=geometricEmission segments w := by
  have hp : geometricPosition segments w.swap=geometricPosition segments w := by
    simp only [geometricPosition,SweepWindow.swap]
    simp only [← v.same_x]
  cases hkind : w.kind with
  | cup => simp [geometricEmission,SweepWindow.swap,hkind,geometricPosition,← v.same_x]
  | cap => simp [geometricEmission,SweepWindow.swap,hkind,geometricPosition,← v.same_x]
  | vertex => exact (hk hkind).elim
  | crossing =>
    have ha : activeAt (segments w.first) w.lower := by simpa [hkind] using v.active_boundary.1
    have hb : activeAt (segments w.second) w.lower := by simpa [hkind] using v.active_boundary.2.1
    have hn := v.below_free w.first w.second v.distinct ha hb w.lower ⟨le_rfl,v.lower_lt⟩
    by_cases hlt : (lines segments w.first).at w.lower<(lines segments w.second).at w.lower
    · simp [geometricEmission,hkind,SweepWindow.swap,hp,geometricPosition,← v.same_x,hlt,not_lt_of_ge hlt.le]
    · have hrev : (lines segments w.second).at w.lower<(lines segments w.first).at w.lower :=
        lt_of_le_of_ne (le_of_not_gt hlt) hn.symm
      simp [geometricEmission,hkind,SweepWindow.swap,hp,geometricPosition,← v.same_x,hlt,hrev]

 theorem SweepStep.geometric_word {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    {before after : List (Fin n)} {word : List Morse.Event}
    (step : SweepStep segments w before after word) (v : Valid segments w)
    (hf : FrontierAt segments before w.lower) : word=geometricEmission segments w := by
  have cupCase (u : SweepWindow n) (v : Valid segments u) (left right : List (Fin n))
      (hf : FrontierAt segments (left++right) u.lower) (hk : u.kind=.cup)
      (hl : ∀ i∈left, (lines segments i).at u.height<(lines segments u.first).at u.height)
      (hr : ∀ i∈right, (lines segments u.first).at u.height<(lines segments i).at u.height) :
      [.cup left.length]=geometricEmission segments u := by
    have hp := cup_position_count (lines segments) left right u.height
      ((lines segments u.first).at u.height) hl hr
    rw [← position_from_frontier segments u _ hf] at hp
    simp [geometricEmission,hk,hp]
  have pairCase (u : SweepWindow n) (v : Valid segments u) (left right : List (Fin n))
      (hf : FrontierAt segments (left++u.first::u.second::right) u.lower) :
      geometricEmission segments u=match u.kind with
        | .cup => [.cup left.length]
        | .cap => [.cap left.length]
        | .vertex => []
        | .crossing => [.crossing (left.length+1) (overFirst (segments u.first) (segments u.second) u.height)] := by
    have hp := position_pair v left right hf
    have ho := (List.pairwise_cons.mp (List.pairwise_append.mp hf.2.2).2.1).1 u.second (by simp)
    cases hk : u.kind <;> simp [geometricEmission,hk,hp,ho]
  cases step with
  | cup l r hk hl hr ho => exact cupCase w v l r hf hk hl hr
  | cup_rev l r hk hl hr ho =>
    rw [← geometricEmission_swap v (by simp [hk])]
    exact cupCase w.swap (v.swap (by simp [hk])) l r hf hk hl hr
  | cap l r hk => simpa [hk] using (pairCase w v l r hf).symm
  | cap_rev l r hk =>
    rw [← geometricEmission_swap v (by simp [hk])]
    simpa [SweepWindow.swap,hk] using (pairCase w.swap (v.swap (by simp [hk])) l r hf).symm
  | crossing l r hk => simpa [hk] using (pairCase w v l r hf).symm
  | crossing_rev l r hk =>
    rw [← geometricEmission_swap v (by simp [hk])]
    simpa [SweepWindow.swap,hk] using (pairCase w.swap (v.swap (by simp [hk])) l r hf).symm
  | vertex l r hk => simp [geometricEmission,hk]

 theorem SweepRun.geometric_word {n : ℕ} {segments : Fin n → Segment}
    {windows : List (SweepWindow n)} {before after : List (Fin n)} {word : List Morse.Event}
    (run : SweepRun segments windows before after word) (lo hi : ℚ)
    (hv : ∀ w∈windows, Valid segments w) (halign : Aligned lo windows hi)
    (hf : FrontierAt segments before lo) : word=windows.flatMap (geometricEmission segments) := by
  induction run generalizing lo with
  | nil => rfl
  | @cons w ws before middle after head tail step rest ih =>
    have hbefore : FrontierAt segments before w.lower := by simpa [halign.1] using hf
    have v := hv w (by simp)
    have hhead := step.geometric_word v hbefore
    have htail := ih w.upper (fun w hw => hv w (by simp [hw])) halign.2 (step.frontier v hbefore)
    simp [hhead,htail]

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.SweepRun.geometric_word
