import JonesRec.SkeinUV.SweepGeometry

namespace JonesRec.SkeinUV.Projection
set_option maxHeartbeats 1200000
open SweepWindow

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

private theorem outside_single {α : Type*} (l r : List α) (a i : α)
    (hn : (l++a::r).Nodup) (hi : i∈l++r) : i≠a := by
  obtain ⟨_,ht,hcross⟩ := List.nodup_append.mp hn
  rcases List.mem_append.mp hi with hi|hi
  · exact hcross i hi a (by simp)
  · intro he; subst i; exact (List.nodup_cons.mp ht).1 hi

private theorem mk_frontier {n : ℕ} (segments : Fin n → Segment) (l : List (Fin n)) (z : ℚ)
    (hs : ∀ i, i∈l ↔ activeAt (segments i) z)
    (ho : OrderedAt (lines segments) z l) : FrontierAt segments l z :=
  ⟨ordered_nodup _ _ _ ho,hs,ho⟩

/-- A cap removes precisely its two incident labels and preserves every
remaining strand. This is a complete frontier statement, not just ordering. -/
theorem cap_frontier {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (hk : w.kind=.cap) (left right : List (Fin n))
    (hf : FrontierAt segments (left++w.first::w.second::right) w.lower) :
    FrontierAt segments (left++right) w.upper := by
  have hout := outside_pair left right w.first w.second
  apply mk_frontier
  · intro i
    rw [v.support_delta i,hk]
    constructor
    · intro hi
      have hh := hout i hf.1 hi
      exact ⟨hh.1,hh.2,(hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)⟩
    · rintro ⟨ha,hb,hi⟩
      have hm := (hf.2.1 i).mpr hi
      simpa [ha,hb] using hm
  · apply cap_order (lines segments) left right w.first w.second w.lower w.upper
      (lt_trans v.lower_lt v.upper_gt) hf.2.2
    intro i hi j hj hn z hz0 hz1
    have hoi := hout i hf.1 hi
    have hoj := hout j hf.1 hj
    have hil := (hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)
    have hjl := (hf.2.1 j).mp (by simp only [List.mem_append,List.mem_cons] at hj ⊢; tauto)
    exact v.free_other i j hn (Or.inl hoi) z ⟨hz0.le,hz1⟩
      ((v.other_active i hoi.1 hoi.2 z ⟨hz0.le,hz1⟩).mp hil)
      ((v.other_active j hoj.1 hoj.2 z ⟨hz0.le,hz1⟩).mp hjl)

/-- The crossing transposition, including support at both boundaries. -/
theorem crossing_frontier {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (hk : w.kind=.crossing) (left right : List (Fin n))
    (hf : FrontierAt segments (left++w.first::w.second::right) w.lower) :
    FrontierAt segments (left++w.second::w.first::right) w.upper := by
  have hout := outside_pair left right w.first w.second
  have persist (i : Fin n) (hi : i∈left++w.first::w.second::right) :
      activeAt (segments i) w.upper := by
    rw [v.support_delta i,hk]
    exact (hf.2.1 i).mp hi
  apply mk_frontier
  · intro i
    rw [v.support_delta i,hk,← hf.2.1 i]
    simp only [List.mem_append,List.mem_cons]
    tauto
  · apply crossing_list_order (lines segments) left right w.first w.second
      w.lower w.height w.upper v.lower_lt v.upper_gt hf.2.2 v.same_x
    intro i hi j hj hn hor z hz0 hz1
    have hother : (i≠w.first ∧ i≠w.second) ∨ (j≠w.first ∧ j≠w.second) := by
      rcases hor with hi'|hj'
      · exact Or.inl (hout i hf.1 (by simp [hi']))
      · exact Or.inr (hout j hf.1 (by simp [hj']))
    exact v.free_other i j hn hother z ⟨hz0.le,hz1⟩
      (v.live_closed i ((hf.2.1 i).mp hi) (persist i hi) z ⟨hz0.le,hz1⟩)
      (v.live_closed j ((hf.2.1 j).mp hj) (persist j hj) z ⟨hz0.le,hz1⟩)

/-- A cup's two outgoing edges are inserted into the horizontal geometric
cut. Support and order are both derived from endpoint validity. -/
theorem cup_frontier {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (hk : w.kind=.cup) (left right : List (Fin n))
    (hf : FrontierAt segments (left++right) w.lower)
    (hleft : ∀ i∈left, (lines segments i).at w.height<(lines segments w.first).at w.height)
    (hright : ∀ i∈right, (lines segments w.first).at w.height<(lines segments i).at w.height)
    (hab : (lines segments w.first).at w.upper<(lines segments w.second).at w.upper) :
    FrontierAt segments (left++w.first::w.second::right) w.upper := by
  have hbound := v.active_boundary
  have ha : activeAt (segments w.first) w.upper := by simpa [hk] using hbound.2.2.1
  have hb : activeAt (segments w.second) w.upper := by simpa [hk] using hbound.2.2.2
  have hout (i : Fin n) (hi : i∈left++right) : i≠w.first ∧ i≠w.second := by
    have hil := (hf.2.1 i).mp hi
    constructor
    · intro he; subst i; simpa [hk] using hbound.1.mp hil
    · intro he; subst i; simpa [hk] using hbound.2.1.mp hil
  have upper (i : Fin n) (hi : i∈left++right) : activeAt (segments i) w.upper :=
    (v.other_active i (hout i hi).1 (hout i hi).2 _
      ⟨(lt_trans v.lower_lt v.upper_gt).le,le_rfl⟩).mp ((hf.2.1 i).mp hi)
  apply mk_frontier
  · intro i
    rw [v.support_delta i,hk,← hf.2.1 i]
    simp only [List.mem_append,List.mem_cons]
    tauto
  · apply cup_list_order (lines segments) left right w.first w.second w.lower w.height w.upper
      ((lines segments w.first).at w.height) v.lower_lt v.upper_gt hf.2.2
    · intro i hi j hj hn z hz0 hz1
      exact v.free_other i j hn (Or.inl (hout i hi)) z ⟨hz0.le,hz1⟩
        (v.live_closed i ((hf.2.1 i).mp hi) (upper i hi) z ⟨hz0.le,hz1⟩)
        (v.live_closed j ((hf.2.1 j).mp hj) (upper j hj) z ⟨hz0.le,hz1⟩)
    · rfl
    · exact v.same_x.symm
    · exact hleft
    · exact hright
    · intro i hi z hz0 hz1
      exact v.above_free i w.first (hout i (by simp [hi])).1 (upper i (by simp [hi])) ha z ⟨hz0,hz1⟩
    · intro j hj z hz0 hz1
      exact v.above_free w.second j (hout j (by simp [hj])).2.symm hb (upper j (by simp [hj])) z ⟨hz0,hz1⟩
    · exact hab

 theorem vertex_frontier {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
    (v : Valid segments w) (hk : w.kind=.vertex) (left right : List (Fin n))
    (hf : FrontierAt segments (left++w.first::right) w.lower) :
    FrontierAt segments (left++w.second::right) w.upper := by
  have hbound := v.active_boundary
  have hb : activeAt (segments w.second) w.upper := by simpa [hk] using hbound.2.2.2
  have ha : activeAt (segments w.first) w.lower := by simpa [hk] using hbound.1
  have hout (i : Fin n) (hi : i∈left++right) : i≠w.first ∧ i≠w.second := by
    refine ⟨outside_single left right w.first i hf.1 hi,?_⟩
    intro he
    have hil := (hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)
    subst i
    simpa [hk] using hbound.2.1.mp hil
  have upper (i : Fin n) (hi : i∈left++right) : activeAt (segments i) w.upper :=
    (v.other_active i (hout i hi).1 (hout i hi).2 _
      ⟨(lt_trans v.lower_lt v.upper_gt).le,le_rfl⟩).mp ((hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto))
  have freeBelow (i : Fin n) (hi : i∈left++right) (z : ℚ)
      (hz0 : w.lower<z) (hz1 : z≤w.height) :
      (lines segments i).at z≠(lines segments w.first).at z := by
    rcases lt_or_eq_of_le hz1 with hz1|rfl
    · exact v.below_free i w.first (hout i hi).1 ((hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)) ha z ⟨hz0.le,hz1⟩
    · exact v.vertex_clear i (hout i hi).1 (hout i hi).2
        ((v.other_active i (hout i hi).1 (hout i hi).2 _ ⟨v.lower_lt.le,v.upper_gt.le⟩).mp
          ((hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)))
  have freeAbove (i : Fin n) (hi : i∈left++right) (z : ℚ)
      (hz0 : w.height<z) (hz1 : z≤w.upper) :
      (lines segments i).at z≠(lines segments w.second).at z :=
    v.above_free i w.second (hout i hi).2 (upper i hi) hb z ⟨hz0,hz1⟩
  apply mk_frontier
  · intro i
    rw [v.support_delta i,hk,← hf.2.1 i]
    have hh : i∈left++right → i≠w.first := fun hi => (hout i hi).1
    simp only [List.mem_append,List.mem_cons] at hh ⊢
    have hd := v.distinct
    tauto
  · apply continuation_list_order (lines segments) left right w.first w.second
      w.lower w.height w.upper v.lower_lt v.upper_gt hf.2.2 v.same_x
    · intro i hi j hj hn z hz0 hz1
      exact v.free_other i j hn (Or.inl (hout i hi)) z ⟨hz0.le,hz1⟩
        (v.live_closed i ((hf.2.1 i).mp (by simp only [List.mem_append,List.mem_cons] at hi ⊢; tauto)) (upper i hi) z ⟨hz0.le,hz1⟩)
        (v.live_closed j ((hf.2.1 j).mp (by simp only [List.mem_append,List.mem_cons] at hj ⊢; tauto)) (upper j hj) z ⟨hz0.le,hz1⟩)
    · intro i hi; exact freeBelow i (by simp [hi])
    · intro i hi; exact freeAbove i (by simp [hi])
    · intro i hi z hz0 hz1; exact (freeBelow i (by simp [hi]) z hz0 hz1).symm
    · intro i hi z hz0 hz1; exact (freeAbove i (by simp [hi]) z hz0 hz1).symm

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.cap_frontier
#print axioms JonesRec.SkeinUV.Projection.crossing_frontier

#print axioms JonesRec.SkeinUV.Projection.cup_frontier
#print axioms JonesRec.SkeinUV.Projection.vertex_frontier
