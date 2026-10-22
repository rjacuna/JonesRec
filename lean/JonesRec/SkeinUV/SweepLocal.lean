import JonesRec.SkeinUV.ProjectionSweep

/-! Local order preservation for the actual four sweep updates. Hypotheses
are affine geometry in a vertex/crossing window, not preservation of a
frontier or correctness of the emitted word. -/
namespace JonesRec.SkeinUV.Projection

variable {α : Type*}

def OrderedAt (lines : α → HeightLine) (z : ℚ) (l : List α) : Prop :=
  l.Pairwise (fun a b => (lines a).at z < (lines b).at z)

/-- Strict order at the bottom persists to the top when the affine strands
have no coincidence in the intervening half-open band. -/
theorem order_across (a b : HeightLine) (lo hi : ℚ) (hlt : lo < hi)
    (hlo : a.at lo < b.at lo)
    (hfree : ∀ z, lo < z → z ≤ hi → a.at z ≠ b.at z) :
    a.at hi < b.at hi := by
  by_contra h
  have hrev : b.at hi < a.at hi :=
    lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hfree hi hlt le_rfl))
  obtain ⟨z,hz0,hz1,he⟩ := reversed_order_forces_crossing a b lo hi hlt hlo hrev
  exact hfree z hz0 hz1.le he

theorem ordered_across (lines : α → HeightLine) (lo hi : ℚ) (l : List α)
    (hlt : lo < hi) (h : OrderedAt lines lo l)
    (hfree : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ z, lo < z → z ≤ hi →
      (lines a).at z ≠ (lines b).at z) : OrderedAt lines hi l := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi' hj' hij
  have ho := List.pairwise_iff_getElem.mp h i j hi' hj' hij
  have hne : l[i] ≠ l[j] := by intro he; rw [he] at ho; exact lt_irrefl _ ho
  exact order_across _ _ lo hi hlt ho
    (hfree _ (List.getElem_mem hi') _ (List.getElem_mem hj') hne)

/-- The direction of the swap is derived from the lower order and the
crossing point, without assuming the upper order. -/
theorem crossing_reverses (a b : HeightLine) (lo event hi : ℚ)
    (hl : lo < event) (hh : event < hi)
    (hlo : a.at lo < b.at lo) (he : a.at event = b.at event) :
    b.at hi < a.at hi := by
  have hs : b.slope < a.slope := by
    dsimp [HeightLine.at] at *
    by_contra h
    have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr hl.le)
    nlinarith
  exact (crossing_order b a event hi hs he.symm).2 hh

private theorem ordered_pair (lines : α → HeightLine) (z : ℚ)
    (left right : List α) (a b : α)
    (hl : OrderedAt lines z left) (hr : OrderedAt lines z right)
    (hab : (lines a).at z < (lines b).at z)
    (hla : ∀ i ∈ left, (lines i).at z < (lines a).at z)
    (hbr : ∀ j ∈ right, (lines b).at z < (lines j).at z) :
    OrderedAt lines z (left ++ a :: b :: right) := by
  apply List.pairwise_append.mpr
  refine ⟨hl,?_,?_⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_cons.mpr ⟨hbr,hr⟩⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hab
    · exact lt_trans hab (hbr j hj)
  · intro i hi j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hla i hi
    · rcases List.mem_cons.mp hj with rfl|hj
      · exact lt_trans (hla i hi) hab
      · exact lt_trans (lt_trans (hla i hi) hab) (hbr j hj)

/-- Insert the two newborn strands at the vertex's horizontal cut. -/
theorem cup_order (lines : α → HeightLine) (left right : List α) (a b : α)
    (event hi x : ℚ) (hh : event < hi)
    (hold : OrderedAt lines hi (left ++ right))
    (ha : (lines a).at event = x) (hb : (lines b).at event = x)
    (hleft : ∀ i ∈ left, (lines i).at event < x)
    (hright : ∀ j ∈ right, x < (lines j).at event)
    (hfreeLeft : ∀ i ∈ left, ∀ z, event < z → z ≤ hi →
      (lines i).at z ≠ (lines a).at z)
    (hfreeRight : ∀ j ∈ right, ∀ z, event < z → z ≤ hi →
      (lines b).at z ≠ (lines j).at z)
    (hab : (lines a).at hi < (lines b).at hi) :
    OrderedAt lines hi (left ++ a :: b :: right) := by
  obtain ⟨hl,hr,_⟩ := List.pairwise_append.mp hold
  apply ordered_pair lines hi left right a b hl hr hab
  · intro i hi'
    apply order_across _ _ event hi hh _ (hfreeLeft i hi')
    simpa [ha] using hleft i hi'
  · intro j hj
    apply order_across _ _ event hi hh _ (hfreeRight j hj)
    simpa [hb] using hright j hj

/-- Cup order from the lower frontier and geometric nonintersection
conditions. No ordering of an output list is assumed. -/
theorem cup_list_order (lines : α → HeightLine) (left right : List α) (a b : α)
    (lo event hi x : ℚ) (hl : lo < event) (hh : event < hi)
    (hold : OrderedAt lines lo (left ++ right))
    (hfreeOld : ∀ i ∈ left ++ right, ∀ j ∈ left ++ right, i ≠ j →
      ∀ z, lo < z → z ≤ hi → (lines i).at z ≠ (lines j).at z)
    (ha : (lines a).at event = x) (hb : (lines b).at event = x)
    (hleft : ∀ i ∈ left, (lines i).at event < x)
    (hright : ∀ j ∈ right, x < (lines j).at event)
    (hfreeLeft : ∀ i ∈ left, ∀ z, event < z → z ≤ hi →
      (lines i).at z ≠ (lines a).at z)
    (hfreeRight : ∀ j ∈ right, ∀ z, event < z → z ≤ hi →
      (lines b).at z ≠ (lines j).at z)
    (hab : (lines a).at hi < (lines b).at hi) :
    OrderedAt lines hi (left ++ a :: b :: right) :=
  cup_order lines left right a b event hi x hh
    (ordered_across lines lo hi _ (lt_trans hl hh) hold hfreeOld)
    ha hb hleft hright hfreeLeft hfreeRight hab

/-- The source's count of old strands to the left of the cup vertex is
exactly the prefix length used in the insertion proof. -/
theorem cup_position_count (lines : α → HeightLine) (left right : List α)
    (event x : ℚ) (hl : ∀ i ∈ left, (lines i).at event < x)
    (hr : ∀ j ∈ right, x < (lines j).at event) :
    (left ++ right).countP (fun i => decide ((lines i).at event < x)) = left.length := by
  have leftFilter : left.filter (fun i => decide ((lines i).at event < x)) = left := by
    apply List.filter_eq_self.mpr
    intro i hi
    exact of_decide_eq_true (by simpa using hl i hi)
  have rightFilter : right.filter (fun i => decide ((lines i).at event < x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simpa using not_lt_of_ge (hr i hi).le
  rw [List.countP_eq_length_filter,List.filter_append,leftFilter,rightFilter,List.append_nil]

/-- Remove adjacent cap strands and transport the remaining order. -/
theorem cap_order (lines : α → HeightLine) (left right : List α) (a b : α)
    (lo hi : ℚ) (hlt : lo < hi)
    (hold : OrderedAt lines lo (left ++ a :: b :: right))
    (hfree : ∀ i ∈ left ++ right, ∀ j ∈ left ++ right, i ≠ j →
      ∀ z, lo < z → z ≤ hi → (lines i).at z ≠ (lines j).at z) :
    OrderedAt lines hi (left ++ right) := by
  apply ordered_across lines lo hi _ hlt _ hfree
  obtain ⟨hl,ht,hcross⟩ := List.pairwise_append.mp hold
  have hr := (List.pairwise_cons.mp (List.pairwise_cons.mp ht).2).2
  apply List.pairwise_append.mpr
  refine ⟨hl,hr,?_⟩
  intro i hi' j hj
  exact hcross i hi' j (by simp [hj])

/-- At an ordinary vertex, incoming and outgoing edges share the same
horizontal point. Strict comparisons with other strands continue through it. -/
theorem continuation_comparison (old fresh other : HeightLine) (lo event hi : ℚ)
    (hl : lo < event) (hh : event < hi) (he : old.at event = fresh.at event)
    (hbelow : old.at lo < other.at lo)
    (hfreeBelow : ∀ z, lo < z → z ≤ event → old.at z ≠ other.at z)
    (hfreeAbove : ∀ z, event < z → z ≤ hi → fresh.at z ≠ other.at z) :
    fresh.at hi < other.at hi := by
  apply order_across _ _ event hi hh _ hfreeAbove
  rw [← he]
  exact order_across _ _ lo event hl hbelow hfreeBelow

/-- All noncrossing pairs retain their order and the distinguished pair
reverses. This proves the complete adjacent-transposition update. -/
theorem crossing_list_order (lines : α → HeightLine) (left right : List α) (a b : α)
    (lo event hi : ℚ) (hl : lo < event) (hh : event < hi)
    (hold : OrderedAt lines lo (left ++ a :: b :: right))
    (he : (lines a).at event = (lines b).at event)
    (hfree : ∀ i ∈ left ++ a :: b :: right, ∀ j ∈ left ++ a :: b :: right,
      i ≠ j → (i ∈ left ∨ j ∈ right) → ∀ z, lo < z → z ≤ hi →
        (lines i).at z ≠ (lines j).at z) :
    OrderedAt lines hi (left ++ b :: a :: right) := by
  obtain ⟨hlower,htail,hcross⟩ := List.pairwise_append.mp hold
  obtain ⟨ha,hbtail⟩ := List.pairwise_cons.mp htail
  obtain ⟨hb,hrlower⟩ := List.pairwise_cons.mp hbtail
  have hab := ha b (by simp)
  have lift (i j : α) (hi' : i ∈ left ++ a :: b :: right)
      (hj' : j ∈ left ++ a :: b :: right) (hn : i ≠ j)
      (hp : i ∈ left ∨ j ∈ right) (hij : (lines i).at lo < (lines j).at lo) :
      (lines i).at hi < (lines j).at hi :=
    order_across _ _ lo hi (lt_trans hl hh) hij (hfree i hi' j hj' hn hp)
  apply ordered_pair lines hi left right b a
  · apply ordered_across lines lo hi left (lt_trans hl hh) hlower
    intro i hi' j hj' hn z hz hz'
    exact hfree i (by simp [hi']) j (by simp [hj']) hn (Or.inl hi') z hz hz'
  · apply ordered_across lines lo hi right (lt_trans hl hh) hrlower
    intro i hi' j hj' hn z hz hz'
    exact hfree i (by simp [hi']) j (by simp [hj']) hn (Or.inr hj') z hz hz'
  · exact crossing_reverses _ _ lo event hi hl hh hab he
  · intro i hi'
    have hib := hcross i hi' b (by simp)
    apply lift i b (by simp [hi']) (by simp) _ (Or.inl hi') hib
    intro hei
    rw [hei] at hib
    exact lt_irrefl _ hib
  · intro j hj'
    have haj := ha j (by simp [hj'])
    apply lift a j (by simp) (by simp [hj']) _ (Or.inr hj') haj
    intro hej
    rw [hej] at haj
    exact lt_irrefl _ haj

/-- Replace the incoming polygon edge by its outgoing edge at an ordinary
vertex. Their common endpoint, not an assumed output ordering, supplies the
comparison across the vertex. -/
theorem continuation_list_order (lines : α → HeightLine) (left right : List α)
    (old fresh : α) (lo event hi : ℚ) (hl : lo < event) (hh : event < hi)
    (hold : OrderedAt lines lo (left ++ old :: right))
    (he : (lines old).at event = (lines fresh).at event)
    (hfreeOther : ∀ i ∈ left ++ right, ∀ j ∈ left ++ right, i ≠ j →
      ∀ z, lo < z → z ≤ hi → (lines i).at z ≠ (lines j).at z)
    (hleftBelow : ∀ i ∈ left, ∀ z, lo < z → z ≤ event →
      (lines i).at z ≠ (lines old).at z)
    (hleftAbove : ∀ i ∈ left, ∀ z, event < z → z ≤ hi →
      (lines i).at z ≠ (lines fresh).at z)
    (hrightBelow : ∀ j ∈ right, ∀ z, lo < z → z ≤ event →
      (lines old).at z ≠ (lines j).at z)
    (hrightAbove : ∀ j ∈ right, ∀ z, event < z → z ≤ hi →
      (lines fresh).at z ≠ (lines j).at z) :
    OrderedAt lines hi (left ++ fresh :: right) := by
  obtain ⟨_,htail,hcross⟩ := List.pairwise_append.mp hold
  obtain ⟨hor,_⟩ := List.pairwise_cons.mp htail
  have hotherLower : OrderedAt lines lo (left ++ right) := by
    obtain ⟨hleft,_,hcross'⟩ := List.pairwise_append.mp hold
    apply List.pairwise_append.mpr
    refine ⟨hleft,(List.pairwise_cons.mp htail).2,?_⟩
    intro i hi' j hj'
    exact hcross' i hi' j (by simp [hj'])
  have hother := ordered_across lines lo hi _ (lt_trans hl hh) hotherLower hfreeOther
  obtain ⟨hleft,hright,hlr⟩ := List.pairwise_append.mp hother
  apply List.pairwise_append.mpr
  refine ⟨hleft,List.pairwise_cons.mpr ⟨?_,hright⟩,?_⟩
  · intro j hj
    exact continuation_comparison _ _ _ lo event hi hl hh he (hor j hj)
      (hrightBelow j hj) (hrightAbove j hj)
  · intro i hi' j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · apply order_across _ _ event hi hh _ (hleftAbove i hi')
      rw [← he]
      exact order_across _ _ lo event hl (hcross i hi' old (by simp)) (hleftBelow i hi')
    · exact hlr i hi' j hj

/-- Active membership on an upward-going edge is exactly its height window. -/
theorem active_up (edge : Segment) (h : edge.start.2.2 < edge.finish.2.2) (z : ℚ) :
    activeAt edge z ↔ edge.start.2.2 < z ∧ z < edge.finish.2.2 := by
  simp [activeAt,min_eq_left h.le,max_eq_right h.le]

/-- A birth changes membership from false to true; reversing the same
geometric inequalities gives the cap death. This is orientation independent. -/
theorem birth_membership (edge : Segment) (lo event hi : ℚ)
    (hmin : min edge.start.2.2 edge.finish.2.2 = event)
    (hl : lo < event) (hh : event < hi)
    (hend : hi < max edge.start.2.2 edge.finish.2.2) :
    ¬activeAt edge lo ∧ activeAt edge hi := by
  unfold activeAt
  rw [hmin]
  exact ⟨fun h => (not_lt_of_ge hl.le) h.1,hh,hend⟩

theorem death_membership (edge : Segment) (lo event hi : ℚ)
    (hmax : max edge.start.2.2 edge.finish.2.2 = event)
    (hl : lo < event) (hh : event < hi)
    (hstart : min edge.start.2.2 edge.finish.2.2 < lo) :
    activeAt edge lo ∧ ¬activeAt edge hi := by
  unfold activeAt
  rw [hmax]
  exact ⟨⟨hstart,hl⟩,fun h => (not_lt_of_ge hh.le) h.2⟩

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.cup_order
#print axioms JonesRec.SkeinUV.Projection.cap_order
#print axioms JonesRec.SkeinUV.Projection.continuation_comparison
#print axioms JonesRec.SkeinUV.Projection.crossing_reverses

#print axioms JonesRec.SkeinUV.Projection.crossing_list_order
#print axioms JonesRec.SkeinUV.Projection.continuation_list_order

#print axioms JonesRec.SkeinUV.Projection.cup_position_count

#print axioms JonesRec.SkeinUV.Projection.cup_list_order
