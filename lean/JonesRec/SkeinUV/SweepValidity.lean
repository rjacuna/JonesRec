import JonesRec.SkeinUV.SweepLocal
import JonesRec.SkeinUV.SweepCrossingConvention

/-! Geometric validity of one slab in an exact polygonal projection.
No field mentions a compiler, an active-list update, or a Morse word. -/
namespace JonesRec.SkeinUV.Projection

inductive SweepKind where
  | cup | cap | vertex | crossing
  deriving DecidableEq, Repr

structure SweepWindow (n : ℕ) where
  lower : ℚ
  height : ℚ
  upper : ℚ
  first : Fin n
  second : Fin n
  kind : SweepKind
  deriving DecidableEq

namespace SweepWindow
variable {n : ℕ}

def born (s : Segment) (w : SweepWindow n) : Prop :=
  min s.start.2.2 s.finish.2.2=w.height ∧ w.upper< max s.start.2.2 s.finish.2.2

def dies (s : Segment) (w : SweepWindow n) : Prop :=
  min s.start.2.2 s.finish.2.2<w.lower ∧ max s.start.2.2 s.finish.2.2=w.height

def through (s : Segment) (w : SweepWindow n) : Prop :=
  min s.start.2.2 s.finish.2.2<w.lower ∧ w.upper< max s.start.2.2 s.finish.2.2

/-- An isolated Morse event. The pair is ordered by polygon incidence at a
vertex (incoming first, outgoing second), not by the compiler's active list.
Nonintersection is imposed only on the actual live parts of the segments. -/
structure Valid (segments : Fin n → Segment) (w : SweepWindow n) : Prop where
  lower_lt : w.lower<w.height
  upper_gt : w.height<w.upper
  distinct : w.first≠w.second
  incidence : match w.kind with
    | .cup => born (segments w.first) w ∧ born (segments w.second) w
    | .cap => dies (segments w.first) w ∧ dies (segments w.second) w
    | .vertex => dies (segments w.first) w ∧ born (segments w.second) w
    | .crossing => through (segments w.first) w ∧ through (segments w.second) w
  other_endpoints : ∀ i, i≠w.first → i≠w.second →
    ¬(w.lower≤(segments i).start.2.2 ∧ (segments i).start.2.2≤w.upper) ∧
    ¬(w.lower≤(segments i).finish.2.2 ∧ (segments i).finish.2.2≤w.upper)
  same_x : (xLine (segments w.first).start (segments w.first).finish).at w.height=
    (xLine (segments w.second).start (segments w.second).finish).at w.height
  depth : match w.kind with
    | .crossing => (atHeight (segments w.first).start (segments w.first).finish w.height).2.1 ≠
        (atHeight (segments w.second).start (segments w.second).finish w.height).2.1
    | _ => (atHeight (segments w.first).start (segments w.first).finish w.height).2.1 =
        (atHeight (segments w.second).start (segments w.second).finish w.height).2.1
  transverse : w.kind≠.vertex →
    (xLine (segments w.first).start (segments w.first).finish).slope ≠
      (xLine (segments w.second).start (segments w.second).finish).slope
  isolated : ∀ i j, i≠j → ∀ z, w.lower≤z → z≤w.upper →
    activeAt (segments i) z → activeAt (segments j) z →
    (xLine (segments i).start (segments i).finish).at z=
      (xLine (segments j).start (segments j).finish).at z →
    z=w.height ∧ ((i=w.first ∧ j=w.second) ∨ (i=w.second ∧ j=w.first))
  vertex_clear : ∀ i, i≠w.first → i≠w.second → activeAt (segments i) w.height →
    (xLine (segments i).start (segments i).finish).at w.height ≠
      (xLine (segments w.first).start (segments w.first).finish).at w.height
end SweepWindow

/-- Endpoint exclusion gives constant support on the closed slab, not only
its open interior. The sample boundaries therefore need no special cases. -/
theorem active_closed_window (edge : Segment) (lo hi z : ℚ) (hz : lo≤z ∧ z≤hi)
    (hs : ¬(lo≤edge.start.2.2 ∧ edge.start.2.2≤hi))
    (hf : ¬(lo≤edge.finish.2.2 ∧ edge.finish.2.2≤hi)) :
    activeAt edge lo ↔ activeAt edge z := by
  have hmin : ¬(lo≤ min edge.start.2.2 edge.finish.2.2 ∧
      min edge.start.2.2 edge.finish.2.2≤hi) := by
    rcases le_total edge.start.2.2 edge.finish.2.2 with h|h
    · simpa [min_eq_left h] using hs
    · simpa [min_eq_right h] using hf
  have hmax : ¬(lo≤ max edge.start.2.2 edge.finish.2.2 ∧
      max edge.start.2.2 edge.finish.2.2≤hi) := by
    rcases le_total edge.start.2.2 edge.finish.2.2 with h|h
    · simpa [max_eq_right h] using hf
    · simpa [max_eq_left h] using hs
  dsimp [activeAt]
  constructor
  · rintro ⟨hl,hh⟩
    constructor
    · linarith
    · by_contra h
      apply hmax
      push Not at h
      constructor <;> linarith
  · rintro ⟨hl,hh⟩
    constructor
    · by_contra h
      apply hmin
      push Not at h
      constructor <;> linarith
    · linarith

/-- The weak limiting order at an event follows from absence of a crossing
strictly below it, even when the two designated edges meet at the event. -/
theorem order_at_limit (a b : HeightLine) (lo hi : ℚ) (hlt : lo<hi)
    (hlo : a.at lo<b.at lo)
    (hfree : ∀ z, lo<z → z<hi → a.at z≠b.at z) : a.at hi≤b.at hi := by
  by_contra h
  obtain ⟨z,hz0,hz1,he⟩ := reversed_order_forces_crossing a b lo hi hlt hlo (lt_of_not_ge h)
  exact hfree z hz0 hz1 he

/-- Strictly ordered lists have no duplicate strand labels. -/
theorem ordered_nodup {α : Type*} (lines : α → HeightLine) (z : ℚ) (l : List α)
    (h : OrderedAt lines z l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hmem => lt_irrefl _ (ha a hmem),ih ht⟩

/-- Split a strictly ordered geometric slice at a point that lies on no
strand. This is the geometric source of the cup's counted insertion slot. -/
theorem split_at_point {α : Type*} (f : α → ℚ) (l : List α) (x : ℚ)
    (h : l.Pairwise (fun a b => f a<f b)) (hne : ∀ a∈l, f a≠x) :
    ∃ left right, l=left++right ∧ (∀ a∈left, f a<x) ∧ (∀ a∈right, x<f a) := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    by_cases hx : f a<x
    · obtain ⟨left,right,he,hl,hr⟩ := ih ht (fun b hb => hne b (by simp [hb]))
      refine ⟨a::left,right,by simp [he],?_,hr⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hx
      · exact hl b hb
    · refine ⟨[],a::l,rfl,by simp,?_⟩
      have hxa : x<f a := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm (hne a (by simp)))
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hxa
      · exact lt_trans hxa (ha b hb)

private theorem no_middle {α : Type*} (f : α → ℚ) (a b : α) (middle tail : List α)
    (hn : (a::middle++b::tail).Nodup)
    (ho : (a::middle++b::tail).Pairwise (fun i j => f i≤f j))
    (he : f a=f b)
    (honly : ∀ i∈a::middle++b::tail, i≠a → i≠b → f i≠f a) : middle=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have hna : i≠a := by
    intro hh
    subst i
    exact (List.nodup_cons.mp hn).1 (by simp [hi])
  have hnb : i≠b := by
    intro hh
    subst i
    exact (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2 b hi b (by simp) rfl
  obtain ⟨ha,ht⟩ := List.pairwise_cons.mp ho
  have hia := ha i (by simp [hi])
  have hib := (List.pairwise_append.mp ht).2.2 i hi b (by simp)
  exact honly i (by simp [hi]) hna hnb (by linarith)

/-- The two edges at one projected double point are adjacent in every
ordered regular slice approaching it. No adjacency assumption is supplied. -/
theorem split_at_double_point {α : Type*} (f : α → ℚ) (l : List α) (a b : α)
    (hab : a≠b) (ha : a∈l) (hb : b∈l) (hn : l.Nodup)
    (ho : l.Pairwise (fun i j => f i≤f j)) (he : f a=f b)
    (honly : ∀ i∈l, i≠a → i≠b → f i≠f a) :
    ∃ left right, l=left++a::b::right ∨ l=left++b::a::right := by
  induction l with
  | nil => simp at ha
  | cons i rest ih =>
    by_cases hia : i=a
    · subst i
      have hb' : b∈rest := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨middle,tail,hrest⟩ := List.mem_iff_append.mp hb'
      subst rest
      have hm := no_middle f a b middle tail hn ho he honly
      subst middle
      exact ⟨[],tail,Or.inl rfl⟩
    · by_cases hib : i=b
      · subst i
        have ha' : a∈rest := (List.mem_cons.mp ha).resolve_left hab
        obtain ⟨middle,tail,hrest⟩ := List.mem_iff_append.mp ha'
        subst rest
        have hm := no_middle f b a middle tail hn ho he.symm
          (fun j hj hjb hja hje => honly j hj hja hjb (hje.trans he.symm))
        subst middle
        exact ⟨[],tail,Or.inr rfl⟩
      · have ha' := (List.mem_cons.mp ha).resolve_left (Ne.symm hia)
        have hb' := (List.mem_cons.mp hb).resolve_left (Ne.symm hib)
        obtain ⟨left,right,h|h⟩ := ih ha' hb' (List.nodup_cons.mp hn).2
          (List.pairwise_cons.mp ho).2 (fun j hj => honly j (by simp [hj]))
        · exact ⟨i::left,right,Or.inl (by simp [h])⟩
        · exact ⟨i::left,right,Or.inr (by simp [h])⟩

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.active_closed_window
#print axioms JonesRec.SkeinUV.Projection.split_at_point

#print axioms JonesRec.SkeinUV.Projection.split_at_double_point
