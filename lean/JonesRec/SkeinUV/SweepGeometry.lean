import JonesRec.SkeinUV.SweepValidity

namespace JonesRec.SkeinUV.Projection
namespace SweepWindow
variable {n : ℕ} {segments : Fin n → Segment} {w : SweepWindow n}
abbrev lines (segments : Fin n → Segment) (i : Fin n) :=
  xLine (segments i).start (segments i).finish

 theorem Valid.other_active (v : Valid segments w) (i : Fin n) (ha : i≠w.first) (hb : i≠w.second)
    (z : ℚ) (hz : w.lower≤z ∧ z≤w.upper) :
    activeAt (segments i) w.lower ↔ activeAt (segments i) z :=
  active_closed_window _ _ _ _ hz (v.other_endpoints i ha hb).1 (v.other_endpoints i ha hb).2

 theorem Valid.before_limit (v : Valid segments w) (i : Fin n)
    (hi : activeAt (segments i) w.lower) :
    w.height≤ max (segments i).start.2.2 (segments i).finish.2.2 := by
  by_cases ha : i=w.first
  · subst i
    have hinc := v.incidence
    cases hk : w.kind <;> simp only [hk,born,dies,through] at hinc <;>
      dsimp [activeAt] at hi <;> rcases hinc with ⟨⟨h1,h2⟩,h3⟩ <;>
      have hh := v.lower_lt <;> have hu := v.upper_gt <;> linarith
  · by_cases hb : i=w.second
    · subst i
      have hinc := v.incidence
      cases hk : w.kind <;> simp only [hk,born,dies,through] at hinc <;>
        dsimp [activeAt] at hi <;> rcases hinc with ⟨h3,⟨h1,h2⟩⟩ <;>
        have hh := v.lower_lt <;> have hu := v.upper_gt <;> linarith
    · have hmax : w.upper< max (segments i).start.2.2 (segments i).finish.2.2 :=
        ((v.other_active i ha hb w.upper ⟨(lt_trans v.lower_lt v.upper_gt).le,le_rfl⟩).mp hi).2
      exact (lt_trans v.upper_gt hmax).le

 theorem Valid.after_limit (v : Valid segments w) (i : Fin n)
    (hi : activeAt (segments i) w.upper) :
    min (segments i).start.2.2 (segments i).finish.2.2≤w.height := by
  by_cases ha : i=w.first
  · subst i
    have hinc := v.incidence
    cases hk : w.kind <;> simp only [hk,born,dies,through] at hinc <;>
      dsimp [activeAt] at hi <;> rcases hinc with ⟨⟨h1,h2⟩,h3⟩ <;>
      have hh := v.lower_lt <;> have hu := v.upper_gt <;> linarith
  · by_cases hb : i=w.second
    · subst i
      have hinc := v.incidence
      cases hk : w.kind <;> simp only [hk,born,dies,through] at hinc <;>
        dsimp [activeAt] at hi <;> rcases hinc with ⟨h3,⟨h1,h2⟩⟩ <;>
        have hh := v.lower_lt <;> have hu := v.upper_gt <;> linarith
    · have hmin : min (segments i).start.2.2 (segments i).finish.2.2<w.lower :=
        ((v.other_active i ha hb w.upper ⟨(lt_trans v.lower_lt v.upper_gt).le,le_rfl⟩).mpr hi).1
      exact (lt_trans hmin v.lower_lt).le

 theorem Valid.live_below (v : Valid segments w) (i : Fin n)
    (hi : activeAt (segments i) w.lower) (z : ℚ) (hz : w.lower≤z ∧ z<w.height) :
    activeAt (segments i) z :=
  ⟨lt_of_lt_of_le hi.1 hz.1,lt_of_lt_of_le hz.2 (v.before_limit i hi)⟩

 theorem Valid.live_above (v : Valid segments w) (i : Fin n)
    (hi : activeAt (segments i) w.upper) (z : ℚ) (hz : w.height<z ∧ z≤w.upper) :
    activeAt (segments i) z :=
  ⟨lt_of_le_of_lt (v.after_limit i hi) hz.1,lt_of_le_of_lt hz.2 hi.2⟩

 theorem Valid.below_free (v : Valid segments w) (i j : Fin n) (hne : i≠j)
    (hi : activeAt (segments i) w.lower) (hj : activeAt (segments j) w.lower)
    (z : ℚ) (hz : w.lower≤z ∧ z<w.height) : (lines segments i).at z≠(lines segments j).at z := by
  intro he
  have h := (v.isolated i j hne z hz.1 (lt_trans hz.2 v.upper_gt).le
    (v.live_below i hi z hz) (v.live_below j hj z hz) he).1
  exact (ne_of_lt hz.2) h

 theorem Valid.above_free (v : Valid segments w) (i j : Fin n) (hne : i≠j)
    (hi : activeAt (segments i) w.upper) (hj : activeAt (segments j) w.upper)
    (z : ℚ) (hz : w.height<z ∧ z≤w.upper) : (lines segments i).at z≠(lines segments j).at z := by
  intro he
  have h := (v.isolated i j hne z (lt_trans v.lower_lt hz.1).le hz.2
    (v.live_above i hi z hz) (v.live_above j hj z hz) he).1
  exact (ne_of_gt hz.1) h

 theorem Valid.limit_order (v : Valid segments w) (active : List (Fin n))
    (hf : FrontierAt segments active w.lower) :
    active.Pairwise (fun i j => (lines segments i).at w.height≤(lines segments j).at w.height) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have ho := List.pairwise_iff_getElem.mp hf.2.2 i j hi hj hij
  have hn : active[i]≠active[j] := hf.1.getElem_inj_iff.not.mpr (Nat.ne_of_lt hij)
  apply order_at_limit _ _ _ _ v.lower_lt ho
  intro z hz0 hz1
  exact v.below_free _ _ hn ((hf.2.1 _).mp (List.getElem_mem hi))
    ((hf.2.1 _).mp (List.getElem_mem hj)) z ⟨hz0.le,hz1⟩

 theorem Valid.double_adjacent (v : Valid segments w) (active : List (Fin n))
    (hf : FrontierAt segments active w.lower)
    (ha : activeAt (segments w.first) w.lower) (hb : activeAt (segments w.second) w.lower) :
    ∃ left right, active=left++w.first::w.second::right ∨
      active=left++w.second::w.first::right := by
  apply split_at_double_point (fun i => (lines segments i).at w.height) active w.first w.second
    v.distinct ((hf.2.1 _).mpr ha) ((hf.2.1 _).mpr hb) hf.1 (v.limit_order active hf) v.same_x
  intro i hi hia hib
  have hmid : activeAt (segments i) w.height :=
    (v.other_active i hia hib _ ⟨v.lower_lt.le,v.upper_gt.le⟩).mp ((hf.2.1 i).mp hi)
  exact v.vertex_clear i hia hib hmid

 theorem Valid.active_boundary (v : Valid segments w) :
    (activeAt (segments w.first) w.lower ↔ w.kind≠.cup) ∧
    (activeAt (segments w.second) w.lower ↔ w.kind=.cap ∨ w.kind=.crossing) ∧
    (activeAt (segments w.first) w.upper ↔ w.kind=.cup ∨ w.kind=.crossing) ∧
    (activeAt (segments w.second) w.upper ↔ w.kind≠.cap) := by
  have hb (s : Segment) (h : born s w) : ¬activeAt s w.lower ∧ activeAt s w.upper :=
    birth_membership s w.lower w.height w.upper h.1 v.lower_lt v.upper_gt h.2
  have hd (s : Segment) (h : dies s w) : activeAt s w.lower ∧ ¬activeAt s w.upper :=
    death_membership s w.lower w.height w.upper h.2 v.lower_lt v.upper_gt h.1
  have ht (s : Segment) (h : through s w) : activeAt s w.lower ∧ activeAt s w.upper := by
    have hh := lt_trans v.lower_lt v.upper_gt
    exact ⟨⟨h.1,lt_trans hh h.2⟩,⟨lt_trans h.1 hh,h.2⟩⟩
  have hinc := v.incidence
  cases hk : w.kind with
  | cup =>
    simp only [hk] at hinc
    obtain ⟨ha0,ha1⟩ := hb _ hinc.1
    obtain ⟨hb0,hb1⟩ := hb _ hinc.2
    simp [hk,ha0,ha1,hb0,hb1]
  | cap =>
    simp only [hk] at hinc
    obtain ⟨ha0,ha1⟩ := hd _ hinc.1
    obtain ⟨hb0,hb1⟩ := hd _ hinc.2
    simp [hk,ha0,ha1,hb0,hb1]
  | vertex =>
    simp only [hk] at hinc
    obtain ⟨ha0,ha1⟩ := hd _ hinc.1
    obtain ⟨hb0,hb1⟩ := hb _ hinc.2
    simp [hk,ha0,ha1,hb0,hb1]
  | crossing =>
    simp only [hk] at hinc
    obtain ⟨ha0,ha1⟩ := ht _ hinc.1
    obtain ⟨hb0,hb1⟩ := ht _ hinc.2
    simp [hk,ha0,ha1,hb0,hb1]

 theorem Valid.live_closed (v : Valid segments w) (i : Fin n)
    (hl : activeAt (segments i) w.lower) (hh : activeAt (segments i) w.upper)
    (z : ℚ) (hz : w.lower≤z ∧ z≤w.upper) : activeAt (segments i) z :=
  ⟨lt_of_lt_of_le hl.1 hz.1,lt_of_le_of_lt hz.2 hh.2⟩

 theorem Valid.free_other (v : Valid segments w) (i j : Fin n) (hne : i≠j)
    (hother : (i≠w.first ∧ i≠w.second) ∨ (j≠w.first ∧ j≠w.second))
    (z : ℚ) (hz : w.lower≤z ∧ z≤w.upper)
    (hi : activeAt (segments i) z) (hj : activeAt (segments j) z) :
    (lines segments i).at z≠(lines segments j).at z := by
  intro he
  obtain ⟨_,hpair⟩ := v.isolated i j hne z hz.1 hz.2 hi hj he
  rcases hother with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hpair with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact h1 ha
  · exact h2 ha
  · exact h2 hb
  · exact h1 hb

 theorem Valid.support_delta (v : Valid segments w) (i : Fin n) :
    activeAt (segments i) w.upper ↔ match w.kind with
      | .cup => i=w.first ∨ i=w.second ∨ activeAt (segments i) w.lower
      | .cap => i≠w.first ∧ i≠w.second ∧ activeAt (segments i) w.lower
      | .vertex => i=w.second ∨ (i≠w.first ∧ activeAt (segments i) w.lower)
      | .crossing => activeAt (segments i) w.lower := by
  obtain ⟨ha0,hb0,ha1,hb1⟩ := v.active_boundary
  have hd := v.distinct
  by_cases he : i=w.first
  · subst i
    cases hk : w.kind <;> simp_all
  · by_cases hf : i=w.second
    · subst i
      cases hk : w.kind <;> simp_all
    · have h := v.other_active i he hf w.upper ⟨(lt_trans v.lower_lt v.upper_gt).le,le_rfl⟩
      cases hk : w.kind <;> simp_all

 theorem Valid.stable_order (v : Valid segments w) (whole sub : List (Fin n))
    (hf : FrontierAt segments whole w.lower)
    (hsub : sub.Sublist whole)
    (hout : ∀ i∈sub, i≠w.first ∧ i≠w.second) : OrderedAt (lines segments) w.upper sub := by
  apply ordered_across (lines segments) w.lower w.upper sub (lt_trans v.lower_lt v.upper_gt)
    (hf.2.2.sublist hsub)
  intro i hi j hj hn z hz0 hz1
  have hilo := (hf.2.1 i).mp (hsub.mem hi)
  have hjlo := (hf.2.1 j).mp (hsub.mem hj)
  have hi' := (v.other_active i (hout i hi).1 (hout i hi).2 z ⟨hz0.le,hz1⟩).mp hilo
  have hj' := (v.other_active j (hout j hj).1 (hout j hj).2 z ⟨hz0.le,hz1⟩).mp hjlo
  exact v.free_other i j hn (Or.inl (hout i hi)) z ⟨hz0.le,hz1⟩ hi' hj'

 def swap (w : SweepWindow n) : SweepWindow n :=
  {w with first:=w.second,second:=w.first}

 theorem Valid.swap (v : Valid segments w) (hk : w.kind≠.vertex) : Valid segments w.swap where
  lower_lt := v.lower_lt
  upper_gt := v.upper_gt
  distinct := v.distinct.symm
  incidence := by
    dsimp [SweepWindow.swap]
    have h := v.incidence
    cases hkind : w.kind <;> simp only [hkind] at h ⊢
    · exact h.symm
    · exact h.symm
    · exact (hk hkind).elim
    · exact h.symm
  other_endpoints := fun i ha hb => v.other_endpoints i hb ha
  same_x := v.same_x.symm
  depth := by
    dsimp [SweepWindow.swap]
    have h := v.depth
    cases hkind : w.kind <;> simp only [hkind] at h ⊢
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
  transverse := fun h => (v.transverse h).symm
  isolated := by
    intro i j hn z hz0 hz1 hi hj he
    obtain ⟨hz,hp|hp⟩ := v.isolated i j hn z hz0 hz1 hi hj he
    · exact ⟨hz,Or.inr hp⟩
    · exact ⟨hz,Or.inl hp⟩
  vertex_clear := by
    intro i ha hb hi he
    exact v.vertex_clear i hb ha hi (he.trans v.same_x.symm)

end SweepWindow
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.SweepWindow.Valid.double_adjacent
