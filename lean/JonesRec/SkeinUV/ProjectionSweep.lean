import JonesRec.SkeinUV.Projection

/-! Geometric lines in the regular-height strips of the production sweep.
This uses exact rational coordinates, as does the source compiler. -/
namespace JonesRec.SkeinUV.Projection

structure HeightLine where
  slope : ℚ
  intercept : ℚ
  deriving DecidableEq

@[ext] theorem HeightLine.ext {a b : HeightLine}
    (hs : a.slope=b.slope) (hc : a.intercept=b.intercept) : a=b := by
  cases a
  cases b
  simp_all

def HeightLine.at (l : HeightLine) (z : ℚ) := l.slope*z+l.intercept

def xLine (p q : SpatialPoint) : HeightLine :=
  ⟨(q.1-p.1)/(q.2.2-p.2.2),p.1-((q.1-p.1)/(q.2.2-p.2.2))*p.2.2⟩

theorem xLine_at (p q : SpatialPoint) (z : ℚ) :
    (xLine p q).at z=(atHeight p q z).1 := by
  dsimp [xLine,HeightLine.at,atHeight,spatialAlong]
  ring

/-- A transverse pair has exactly one crossing height. -/
def crossingHeight (a b : HeightLine) := (b.intercept-a.intercept)/(a.slope-b.slope)

theorem crossingHeight_iff (a b : HeightLine) (h : a.slope≠b.slope) (z : ℚ) :
    a.at z=b.at z ↔ z=crossingHeight a b := by
  dsimp [HeightLine.at,crossingHeight]
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  constructor <;> intro hh <;> nlinarith

/-- The active-strand order swaps at a transverse crossing. This is the
geometric reason for the compiler's adjacent transposition. -/
theorem crossing_order (a b : HeightLine) (z0 z : ℚ)
    (h : a.slope<b.slope) (hz : a.at z0=b.at z0) :
    (z<z0 → b.at z<a.at z) ∧ (z0<z → a.at z<b.at z) := by
  dsimp [HeightLine.at] at *
  constructor
  · intro hh
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hh)]
  · intro hh
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hh)]

/-- Reversal of horizontal order forces an actual rational crossing in
between. No appeal to connectedness of the rational numbers is needed. -/
theorem reversed_order_forces_crossing (a b : HeightLine) (lo hi : ℚ)
    (hlohi : lo<hi) (hlo : a.at lo<b.at lo) (hhi : b.at hi<a.at hi) :
    ∃ z : ℚ, lo<z ∧ z<hi ∧ a.at z=b.at z := by
  have hs : b.slope<a.slope := by
    by_contra h
    have hh : a.slope≤b.slope := le_of_not_gt h
    have hp := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hlohi.le)
    dsimp [HeightLine.at] at hlo hhi
    nlinarith
  refine ⟨crossingHeight a b,?_,?_,?_⟩
  · dsimp [crossingHeight]
    apply (lt_div_iff₀ (sub_pos.mpr hs)).2
    dsimp [HeightLine.at] at hlo
    linarith
  · dsimp [crossingHeight]
    apply (div_lt_iff₀ (sub_pos.mpr hs)).2
    dsimp [HeightLine.at] at hhi
    linarith
  · exact (crossingHeight_iff a b (ne_of_gt hs) _).2 rfl

/-- No additional transverse crossing can occur in a strip that contains
none of the enumerated crossing heights. -/
theorem no_hidden_crossing (a b : HeightLine) (lo hi : ℚ)
    (h : a.slope≠b.slope) (hc : ¬lo<crossingHeight a b ∨ ¬crossingHeight a b<hi) :
    ∀ z, lo<z → z<hi → a.at z≠b.at z := by
  intro z hlo hhi he
  have hz := (crossingHeight_iff a b h z).1 he
  subst z
  rcases hc with hc|hc
  · exact hc hlo
  · exact hc hhi

structure Segment where
  start : SpatialPoint
  finish : SpatialPoint
  deriving DecidableEq

structure Crossing (n : ℕ) where
  first : Fin n
  second : Fin n
  point : Point
  deriving DecidableEq

/-- The source tests each eligible unordered pair once. `eligible` records
only the source's exclusion of adjacent edges of the same component. -/
def crossingFor {n : ℕ} (segments : Fin n → Segment) (i j : Fin n) : Option (Crossing n) :=
  (intersection (project (segments i).start) (project (segments i).finish)
    (project (segments j).start) (project (segments j).finish)).map fun p => ⟨i,j,p⟩

def allCrossings {n : ℕ} (segments : Fin n → Segment) (eligible : Fin n → Fin n → Bool) :
    List (Crossing n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
    if i<j ∧ eligible i j then crossingFor segments i j else none

/-- Exhaustive event production from the actual pairwise segment formula.
This is not a statement about a supplied list of crossing witnesses. -/
theorem allCrossings_iff {n : ℕ} (segments : Fin n → Segment)
    (eligible : Fin n → Fin n → Bool) (e : Crossing n) :
    e ∈ allCrossings segments eligible ↔ e.first<e.second ∧ eligible e.first e.second ∧
      intersection (project (segments e.first).start) (project (segments e.first).finish)
        (project (segments e.second).start) (project (segments e.second).finish)=some e.point := by
  simp only [allCrossings,List.mem_flatMap,List.mem_finRange,true_and,List.mem_filterMap]
  constructor
  · rintro ⟨i,j,h⟩
    split_ifs at h with hij
    · unfold crossingFor at h
      obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨hij.1,hij.2,hp⟩
  · rintro ⟨hij,hel,hpoint⟩
    refine ⟨e.first,e.second,?_⟩
    rw [if_pos ⟨hij,hel⟩]
    simp only [crossingFor,hpoint,Option.map_some]

def sortedCrossings {n : ℕ} (segments : Fin n → Segment) (eligible : Fin n → Fin n → Bool) :=
  (allCrossings segments eligible).mergeSort (fun a b => a.point.2≤b.point.2)

theorem mem_sortedCrossings {n : ℕ} (segments : Fin n → Segment)
    (eligible : Fin n → Fin n → Bool) (e : Crossing n) :
    e ∈ sortedCrossings segments eligible ↔ e ∈ allCrossings segments eligible := by
  exact (List.mergeSort_perm _ _).mem_iff

/-- Every proper transverse intersection occurs in the emitted crossing
collection, and conversely. Completeness holds for arbitrary polygon size. -/
theorem allCrossings_complete {n : ℕ} (segments : Fin n → Segment)
    (eligible : Fin n → Fin n → Bool) (i j : Fin n) (z : Point)
    (hij : i<j) (hel : eligible i j)
    (hd : denominator (project (segments i).start) (project (segments i).finish)
      (project (segments j).start) (project (segments j).finish)≠0) :
    (⟨i,j,z⟩ : Crossing n) ∈ allCrossings segments eligible ↔
    ∃ t u : ℚ, 0<t ∧ t<1 ∧ 0<u ∧ u<1 ∧
      along (project (segments i).start) (project (segments i).finish) t=z ∧
      along (project (segments j).start) (project (segments j).finish) u=z := by
  rw [allCrossings_iff]
  simp only [hij,hel,true_and]
  exact intersection_iff _ _ _ _ _ hd

/-- The determinant of the directed projected strands records the same
orientation as their height-normalized slopes, including downward strands. -/
theorem determinant_slope (a b : Segment)
    (ha : a.finish.2.2≠a.start.2.2) (hb : b.finish.2.2≠b.start.2.2) :
    denominator (project a.start) (project a.finish) (project b.start) (project b.finish) =
      ((xLine a.start a.finish).slope-(xLine b.start b.finish).slope)*
        (a.finish.2.2-a.start.2.2)*(b.finish.2.2-b.start.2.2) := by
  have hea : (xLine a.start a.finish).slope*(a.finish.2.2-a.start.2.2)=a.finish.1-a.start.1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ha)
  have heb : (xLine b.start b.finish).slope*(b.finish.2.2-b.start.2.2)=b.finish.1-b.start.1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hb)
  dsimp [denominator,det,difference,project]
  linear_combination -(b.finish.2.2-b.start.2.2)*hea + (a.finish.2.2-a.start.2.2)*heb

/-- `data==active[p]` is positive precisely when the geometrically left
strand passes over the other strand, using y as depth in the x-z projection. -/
def overFirst (a b : Segment) (z : ℚ) : Bool :=
  decide ((atHeight a.start a.finish z).2.1 > (atHeight b.start b.finish z).2.1)

theorem overFirst_iff (a b : Segment) (z : ℚ) : overFirst a b z=true ↔
    (atHeight a.start a.finish z).2.1 > (atHeight b.start b.finish z).2.1 := by
  simp [overFirst]

/-- The two endpoints of a segment are the only heights at which its
membership in the active frontier can change. -/
def activeAt (edge : Segment) (z : ℚ) : Prop :=
  min edge.start.2.2 edge.finish.2.2<z ∧ z<max edge.start.2.2 edge.finish.2.2

theorem active_constant_between_vertices (edge : Segment) (lo hi x y : ℚ)
    (hx : lo<x ∧ x<hi) (hy : lo<y ∧ y<hi)
    (hstart : ¬(lo<edge.start.2.2 ∧ edge.start.2.2<hi))
    (hfinish : ¬(lo<edge.finish.2.2 ∧ edge.finish.2.2<hi)) :
    activeAt edge x ↔ activeAt edge y := by
  have forward : ∀ x y : ℚ, lo<x ∧ x<hi → lo<y ∧ y<hi → activeAt edge x → activeAt edge y := by
    intro a b ha hb hab
    have hmin : ¬(lo<min edge.start.2.2 edge.finish.2.2 ∧ min edge.start.2.2 edge.finish.2.2<hi) := by
      rcases le_total edge.start.2.2 edge.finish.2.2 with hh|hh
      · simpa only [min_eq_left hh] using hstart
      · simpa only [min_eq_right hh] using hfinish
    have hmax : ¬(lo<max edge.start.2.2 edge.finish.2.2 ∧ max edge.start.2.2 edge.finish.2.2<hi) := by
      rcases le_total edge.start.2.2 edge.finish.2.2 with hh|hh
      · simpa only [max_eq_right hh] using hfinish
      · simpa only [max_eq_left hh] using hstart
    have hlow : min edge.start.2.2 edge.finish.2.2≤lo := by
      by_contra hh
      apply hmin
      exact ⟨lt_of_not_ge hh,lt_trans hab.1 ha.2⟩
    have hhigh : hi≤max edge.start.2.2 edge.finish.2.2 := by
      by_contra hh
      apply hmax
      exact ⟨lt_trans ha.1 hab.2,lt_of_not_ge hh⟩
    exact ⟨lt_of_le_of_lt hlow hb.1,lt_of_lt_of_le hb.2 hhigh⟩
  exact ⟨forward x y hx hy,forward y x hy hx⟩

/-- Relative left-to-right order is constant throughout every crossing-free
height band, rather than just at the chosen sample height. -/
theorem order_constant_between_crossings (a b : HeightLine) (lo hi x y : ℚ)
    (hx : lo<x ∧ x<hi) (hy : lo<y ∧ y<hi)
    (hfree : ∀ z, lo<z → z<hi → a.at z≠b.at z) :
    a.at x<b.at x ↔ a.at y<b.at y := by
  have forward : ∀ x y : ℚ, lo<x ∧ x<hi → lo<y ∧ y<hi → a.at x<b.at x → a.at y<b.at y := by
    intro x y hx hy hxy
    by_contra hh
    have hrev : b.at y<a.at y := lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm (hfree y hy.1 hy.2))
    rcases lt_trichotomy x y with hlt|rfl|hlt
    · obtain ⟨z,hxz,hzy,he⟩ := reversed_order_forces_crossing a b x y hlt hxy hrev
      exact hfree z (lt_trans hx.1 hxz) (lt_trans hzy hy.2) he
    · linarith
    · obtain ⟨z,hyz,hzx,he⟩ := reversed_order_forces_crossing b a y x hlt hrev hxy
      exact hfree z (lt_trans hy.1 hyz) (lt_trans hzx hx.2) he.symm
  exact ⟨forward x y hx hy,forward y x hy hx⟩

/-- Geometric meaning of the active list at a regular height. -/
def FrontierAt {n : ℕ} (segments : Fin n → Segment) (active : List (Fin n)) (z : ℚ) : Prop :=
  active.Nodup ∧ (∀ i, i∈active ↔ activeAt (segments i) z) ∧
    active.Pairwise (fun i j => (xLine (segments i).start (segments i).finish).at z <
      (xLine (segments j).start (segments j).finish).at z)

/-- A correct frontier at one sample height is correct throughout the whole
band. This is the invariant used between consecutive compiler events. -/
theorem frontier_constant_on_band {n : ℕ} (segments : Fin n → Segment)
    (active : List (Fin n)) (lo hi x y : ℚ) (hx : lo<x ∧ x<hi) (hy : lo<y ∧ y<hi)
    (hendpoints : ∀ i, ¬(lo<(segments i).start.2.2 ∧ (segments i).start.2.2<hi) ∧
      ¬(lo<(segments i).finish.2.2 ∧ (segments i).finish.2.2<hi))
    (hcrossings : ∀ i∈active, ∀ j∈active, i≠j → ∀ z, lo<z → z<hi →
      (xLine (segments i).start (segments i).finish).at z≠
      (xLine (segments j).start (segments j).finish).at z)
    (h : FrontierAt segments active x) : FrontierAt segments active y := by
  refine ⟨h.1,?_,?_⟩
  · intro i
    rw [h.2.1 i]
    exact active_constant_between_vertices (segments i) lo hi x y hx hy (hendpoints i).1 (hendpoints i).2
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi' hj' hij
    have hold := List.pairwise_iff_getElem.mp h.2.2 i j hi' hj' hij
    have hne : active[i]≠active[j] := (h.1.getElem_inj_iff).not.mpr (Nat.ne_of_lt hij)
    exact (order_constant_between_crossings _ _ lo hi x y hx hy
      (hcrossings _ (List.getElem_mem hi') _ (List.getElem_mem hj') hne)).mp hold

/-- Height normalization lies strictly in the edge exactly when that edge
meets the horizontal slice in its interior. -/
theorem active_parameter_open (edge : Segment) (z : ℚ) (h : activeAt edge z) :
    0<(z-edge.start.2.2)/(edge.finish.2.2-edge.start.2.2) ∧
      (z-edge.start.2.2)/(edge.finish.2.2-edge.start.2.2)<1 := by
  rcases le_total edge.start.2.2 edge.finish.2.2 with hz|hz
  · have h1 : edge.start.2.2<z := by simpa [activeAt,min_eq_left hz] using h.1
    have h2 : z<edge.finish.2.2 := by simpa [activeAt,max_eq_right hz] using h.2
    have hd : 0<edge.finish.2.2-edge.start.2.2 := by linarith
    exact ⟨div_pos (by linarith) hd,(div_lt_one hd).2 (by linarith)⟩
  · have h1 : edge.finish.2.2<z := by simpa [activeAt,min_eq_right hz] using h.1
    have h2 : z<edge.start.2.2 := by simpa [activeAt,max_eq_left hz] using h.2
    have hd : edge.finish.2.2-edge.start.2.2<0 := by linarith
    exact ⟨div_pos_of_neg_of_neg (by linarith) hd,(div_lt_iff_of_neg hd).2 (by linarith)⟩

theorem active_nonhorizontal (edge : Segment) (z : ℚ) (h : activeAt edge z) :
    edge.finish.2.2≠edge.start.2.2 := by
  intro he
  simp [activeAt,he] at h
  linarith

/-- A horizontal coincidence between two live transverse edges is exactly
one of the intersections generated by the source formula. -/
theorem active_intersection (a b : Segment) (z : ℚ)
    (ha : activeAt a z) (hb : activeAt b z)
    (hd : denominator (project a.start) (project a.finish) (project b.start) (project b.finish)≠0)
    (hx : (xLine a.start a.finish).at z=(xLine b.start b.finish).at z) :
    intersection (project a.start) (project a.finish) (project b.start) (project b.finish)=
      some ((xLine a.start a.finish).at z,z) := by
  rw [intersection_iff _ _ _ _ _ hd]
  obtain ⟨ha0,ha1⟩ := active_parameter_open a z ha
  obtain ⟨hb0,hb1⟩ := active_parameter_open b z hb
  refine ⟨_,_,ha0,ha1,hb0,hb1,?_,?_⟩
  · apply Prod.ext
    · exact (xLine_at a.start a.finish z).symm
    · exact atHeight_height a.start a.finish z (active_nonhorizontal a z ha)
  · apply Prod.ext
    · exact (xLine_at b.start b.finish z).symm.trans hx.symm
    · exact atHeight_height b.start b.finish z (active_nonhorizontal b z hb)

/-- The absence of generated crossing events in a band supplies the
no-crossing premise of the frontier invariant; it is not a separate
caller-supplied fact about the interval. -/
theorem no_crossing_of_event_absence {n : ℕ} (segments : Fin n → Segment)
    (eligible : Fin n → Fin n → Bool) (i j : Fin n) (hij : i<j) (hel : eligible i j)
    (lo hi z : ℚ) (hz : lo<z ∧ z<hi)
    (ha : activeAt (segments i) z) (hb : activeAt (segments j) z)
    (hd : denominator (project (segments i).start) (project (segments i).finish)
      (project (segments j).start) (project (segments j).finish)≠0)
    (hevents : ∀ e∈allCrossings segments eligible, ¬(lo<e.point.2 ∧ e.point.2<hi)) :
    (xLine (segments i).start (segments i).finish).at z≠
      (xLine (segments j).start (segments j).finish).at z := by
  intro hx
  have hc := active_intersection (segments i) (segments j) z ha hb hd hx
  let e : Crossing n := ⟨i,j,((xLine (segments i).start (segments i).finish).at z,z)⟩
  have he : e∈allCrossings segments eligible := (allCrossings_iff _ _ _).2 ⟨hij,hel,hc⟩
  exact hevents e he hz

/-- Distinct parallel projected lines cannot meet. Thus distinctness of the
projected lines, rather than a blanket transversality assumption on all
pairs, suffices to derive crossing absence from the generated event list. -/
theorem no_crossing_of_distinct_lines {n : ℕ} (segments : Fin n → Segment)
    (eligible : Fin n → Fin n → Bool) (i j : Fin n) (hij : i<j) (hel : eligible i j)
    (lo hi z : ℚ) (hz : lo<z ∧ z<hi)
    (ha : activeAt (segments i) z) (hb : activeAt (segments j) z)
    (hdist : xLine (segments i).start (segments i).finish ≠
      xLine (segments j).start (segments j).finish)
    (hevents : ∀ e∈allCrossings segments eligible, ¬(lo<e.point.2 ∧ e.point.2<hi)) :
    (xLine (segments i).start (segments i).finish).at z ≠
      (xLine (segments j).start (segments j).finish).at z := by
  intro he
  have hs : (xLine (segments i).start (segments i).finish).slope ≠
      (xLine (segments j).start (segments j).finish).slope := by
    intro hs
    apply hdist
    have hc : (xLine (segments i).start (segments i).finish).intercept =
        (xLine (segments j).start (segments j).finish).intercept := by
      dsimp [HeightLine.at] at he
      rw [hs] at he
      linarith
    exact HeightLine.ext hs hc
  have hd : denominator (project (segments i).start) (project (segments i).finish)
      (project (segments j).start) (project (segments j).finish) ≠ 0 := by
    rw [determinant_slope _ _ (active_nonhorizontal _ _ ha) (active_nonhorizontal _ _ hb)]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs)
      (sub_ne_zero.mpr (active_nonhorizontal _ _ ha)))
      (sub_ne_zero.mpr (active_nonhorizontal _ _ hb))
  exact no_crossing_of_event_absence segments eligible i j hij hel lo hi z hz ha hb hd hevents he

/-- Two distinct height lines which share an endpoint can meet only at its
height. This justifies skipping adjacent polygon edges in pair enumeration:
the common endpoint is never an interior slice of either incident edge. -/
theorem shared_endpoint_only (a b : HeightLine) (endpoint z : ℚ)
    (hdist : a ≠ b) (he : a.at endpoint=b.at endpoint) (hz : a.at z=b.at z) :
    z=endpoint := by
  have hs : a.slope ≠ b.slope := by
    intro hs
    apply hdist
    have hc : a.intercept=b.intercept := by
      dsimp [HeightLine.at] at he
      rw [hs] at he
      linarith
    exact HeightLine.ext hs hc
  exact (crossingHeight_iff a b hs z).mp hz |>.trans
    ((crossingHeight_iff a b hs endpoint).mp he).symm

theorem active_not_endpoint (edge : Segment) (z : ℚ) (h : activeAt edge z) :
    z ≠ edge.start.2.2 ∧ z ≠ edge.finish.2.2 := by
  rcases le_total edge.start.2.2 edge.finish.2.2 with hh|hh
  · simp only [activeAt,min_eq_left hh,max_eq_right hh] at h
    exact ⟨ne_of_gt h.1,ne_of_lt h.2⟩
  · simp only [activeAt,min_eq_right hh,max_eq_left hh] at h
    exact ⟨ne_of_lt h.2,ne_of_gt h.1⟩

/-- The active-list invariant throughout a band follows from the generated
crossing collection and geometric endpoint data. Skipped pairs are adjacent
edges with a shared endpoint; parallel distinct lines are allowed. -/
theorem frontier_from_generated_band {n : ℕ} (segments : Fin n → Segment)
    (eligible : Fin n → Fin n → Bool) (active : List (Fin n))
    (lo hi x y : ℚ) (hx : lo<x ∧ x<hi) (hy : lo<y ∧ y<hi)
    (hendpoints : ∀ i, ¬(lo<(segments i).start.2.2 ∧ (segments i).start.2.2<hi) ∧
      ¬(lo<(segments i).finish.2.2 ∧ (segments i).finish.2.2<hi))
    (hdistinct : ∀ i j, i≠j → xLine (segments i).start (segments i).finish ≠
      xLine (segments j).start (segments j).finish)
    (hskipped : ∀ i j, i<j → eligible i j=false → ∃ z,
      (z=(segments i).start.2.2 ∨ z=(segments i).finish.2.2) ∧
      (xLine (segments i).start (segments i).finish).at z=
        (xLine (segments j).start (segments j).finish).at z)
    (hevents : ∀ e∈allCrossings segments eligible, ¬(lo<e.point.2 ∧ e.point.2<hi))
    (h : FrontierAt segments active x) : FrontierAt segments active y := by
  have pair (i j : Fin n) (hij : i<j) (z : ℚ) (hz : lo<z ∧ z<hi)
      (ha : activeAt (segments i) z) (hb : activeAt (segments j) z) :
      (xLine (segments i).start (segments i).finish).at z ≠
        (xLine (segments j).start (segments j).finish).at z := by
    have hd := hdistinct i j (ne_of_lt hij)
    cases hel : eligible i j with
    | true =>
      exact no_crossing_of_distinct_lines segments eligible i j hij hel
        lo hi z hz ha hb hd hevents
    | false =>
      obtain ⟨endpoint,hend,he⟩ := hskipped i j hij hel
      intro heq
      have hz' := shared_endpoint_only _ _ endpoint z hd he heq
      obtain ⟨hneStart,hneFinish⟩ := active_not_endpoint (segments i) z ha
      rcases hend with hend|hend
      · exact hneStart (hz'.trans hend)
      · exact hneFinish (hz'.trans hend)
  apply frontier_constant_on_band segments active lo hi x y hx hy hendpoints _ h
  intro i hi' j hj' hij z hz0 hz1
  have ha : activeAt (segments i) z :=
    (active_constant_between_vertices _ lo hi x z hx ⟨hz0,hz1⟩
      (hendpoints i).1 (hendpoints i).2).mp ((h.2.1 i).mp hi')
  have hb : activeAt (segments j) z :=
    (active_constant_between_vertices _ lo hi x z hx ⟨hz0,hz1⟩
      (hendpoints j).1 (hendpoints j).2).mp ((h.2.1 j).mp hj')
  rcases lt_or_gt_of_ne hij with hij|hji
  · exact pair i j hij z ⟨hz0,hz1⟩ ha hb
  · exact (pair j i hji z ⟨hz0,hz1⟩ hb ha).symm

/-- Consecutive entries in a strictly height-sorted event list enclose no
other event. Applies to the combined list of vertices and crossings. -/
theorem consecutive_event_gap {α : Type*} (height : α → ℚ)
    (before after : List α) (lower upper e : α)
    (hsorted : (before ++ lower :: upper :: after).Pairwise
      (fun a b => height a < height b))
    (he : e ∈ before ++ lower :: upper :: after) :
    ¬(height lower < height e ∧ height e < height upper) := by
  obtain ⟨_,htail,hcross⟩ := List.pairwise_append.mp hsorted
  obtain ⟨hlower,htail⟩ := List.pairwise_cons.mp htail
  obtain ⟨hupper,_⟩ := List.pairwise_cons.mp htail
  intro hbetween
  rcases List.mem_append.mp he with he|he
  · have h := hcross e he lower (by simp)
    linarith [hbetween.1]
  · rcases List.mem_cons.mp he with rfl|he
    · exact lt_irrefl _ hbetween.1
    · rcases List.mem_cons.mp he with rfl|he
      · exact lt_irrefl _ hbetween.2
      · have h := hupper e he
        linarith [hbetween.2]

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.crossing_order
#print axioms JonesRec.SkeinUV.Projection.reversed_order_forces_crossing
#print axioms JonesRec.SkeinUV.Projection.determinant_slope
#print axioms JonesRec.SkeinUV.Projection.allCrossings_complete
#print axioms JonesRec.SkeinUV.Projection.overFirst_iff

#print axioms JonesRec.SkeinUV.Projection.frontier_constant_on_band

#print axioms JonesRec.SkeinUV.Projection.no_crossing_of_event_absence

#print axioms JonesRec.SkeinUV.Projection.no_crossing_of_distinct_lines
#print axioms JonesRec.SkeinUV.Projection.shared_endpoint_only

#print axioms JonesRec.SkeinUV.Projection.consecutive_event_gap

#print axioms JonesRec.SkeinUV.Projection.frontier_from_generated_band
