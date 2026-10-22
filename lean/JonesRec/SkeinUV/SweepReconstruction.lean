import JonesRec.SkeinUV.SweepRealization

/-! Geometric gluing of the complete Morse presentation. The pieces use the
original segment maps, including depth: gluing them does not approximate,
redraw, or replace the input spatial curves. -/
namespace JonesRec.SkeinUV.Projection
open SweepWindow

abbrev RealPoint := ℝ × ℝ × ℝ

def segmentPoint (s : Segment) (t : ℝ) : RealPoint :=
  ((s.start.1:ℝ)+t*((s.finish.1:ℝ)-(s.start.1:ℝ)),
   (s.start.2.1:ℝ)+t*((s.finish.2.1:ℝ)-(s.start.2.1:ℝ)),
   (s.start.2.2:ℝ)+t*((s.finish.2.2:ℝ)-(s.start.2.2:ℝ)))

def polygonCarrier {n : ℕ} (segments : Fin n → Segment) : Set RealPoint :=
  {p | ∃ i t, 0≤t ∧ t≤1 ∧ segmentPoint (segments i) t=p}

def spatialSlab {n : ℕ} (segments : Fin n → Segment) (lo hi : ℚ) : Set RealPoint :=
  {p | p∈polygonCarrier segments ∧ (lo:ℝ)≤p.2.2 ∧ p.2.2≤(hi:ℝ)}

/-- The lower boundary plus all closed event slabs. Consecutive slabs meet
at exactly their common cut height. -/
def gluedCarrier {n : ℕ} (segments : Fin n → Segment) (lo : ℚ)
    (windows : List (SweepWindow n)) : Set RealPoint :=
  spatialSlab segments lo lo ∪ {p | ∃ w∈windows, p∈spatialSlab segments w.lower w.upper}

 theorem aligned_order {n : ℕ} (segments : Fin n → Segment)
    (windows : List (SweepWindow n)) (lo hi : ℚ)
    (hv : ∀ w∈windows, Valid segments w) (ha : Aligned lo windows hi) : lo≤hi := by
  induction windows generalizing lo with
  | nil => exact (show lo=hi from ha).le
  | cons w ws ih =>
    obtain ⟨rfl,ht⟩ := ha
    have v := hv w (by simp)
    exact le_trans (lt_trans v.lower_lt v.upper_gt).le (ih w.upper (fun w hw => hv w (by simp [hw])) ht)

 theorem slab_cover {n : ℕ} (segments : Fin n → Segment) (windows : List (SweepWindow n))
    (lo hi : ℚ) (hv : ∀ w∈windows, Valid segments w) (ha : Aligned lo windows hi)
    (z : ℝ) : (z=(lo:ℝ) ∨ ∃ w∈windows, (w.lower:ℝ)≤z ∧ z≤(w.upper:ℝ)) ↔
      (lo:ℝ)≤z ∧ z≤(hi:ℝ) := by
  induction windows generalizing lo with
  | nil =>
    have h : lo=hi := ha
    subst hi
    simp only [List.not_mem_nil,false_and,exists_false,or_false]
    constructor
    · rintro rfl; exact ⟨le_rfl,le_rfl⟩
    · intro h; exact le_antisymm h.2 h.1
  | cons w ws ih =>
    obtain ⟨rfl,ht⟩ := ha
    have v := hv w (by simp)
    have hw : (w.lower:ℝ)≤(w.upper:ℝ) := by exact_mod_cast (lt_trans v.lower_lt v.upper_gt).le
    have hu : (w.upper:ℝ)≤(hi:ℝ) := by
      exact_mod_cast aligned_order segments ws w.upper hi (fun w hw => hv w (by simp [hw])) ht
    have hit := ih w.upper (fun w hw => hv w (by simp [hw])) ht
    constructor
    · rintro (rfl|⟨u,hu',hz⟩)
      · exact ⟨le_rfl,le_trans hw hu⟩
      · rcases List.mem_cons.mp hu' with rfl|hu'
        · exact ⟨hz.1,le_trans hz.2 hu⟩
        · have htail := hit.mp (Or.inr ⟨u,hu',hz⟩)
          exact ⟨le_trans hw htail.1,htail.2⟩
    · intro hz
      by_cases htop : z≤(w.upper:ℝ)
      · exact Or.inr ⟨w,by simp,hz.1,htop⟩
      · have htail := hit.mpr ⟨(lt_of_not_ge htop).le,hz.2⟩
        rcases htail with heq|⟨u,hu',hz'⟩
        · exact Or.inr ⟨w,by simp,by rw [heq]; exact hw,by rw [heq]⟩
        · exact Or.inr ⟨u,by simp [hu'],hz'⟩

/-- Exact reconstruction of the original spatial image from its event
slabs, over real segment parameters, not just rational sample points. -/
theorem gluedCarrier_eq {n : ℕ} (segments : Fin n → Segment) (windows : List (SweepWindow n))
    (lo hi : ℚ) (hv : ∀ w∈windows, Valid segments w) (ha : Aligned lo windows hi) :
    gluedCarrier segments lo windows=spatialSlab segments lo hi := by
  ext p
  have hc := slab_cover segments windows lo hi hv ha p.2.2
  constructor
  · rintro (h|⟨w,hw,h⟩)
    · exact ⟨h.1,hc.mp (Or.inl (le_antisymm h.2.2 h.2.1))⟩
    · exact ⟨h.1,hc.mp (Or.inr ⟨w,hw,h.2⟩)⟩
  · rintro ⟨hp,hz⟩
    rcases hc.mpr hz with heq|⟨w,hw,hz'⟩
    · exact Or.inl ⟨hp,by rw [heq]; exact ⟨le_rfl,le_rfl⟩⟩
    · exact Or.inr ⟨w,hw,hp,hz'⟩

/-- A geometric Morse realization retains the original spatial pieces and
reads its elementary symbols directly from their critical geometry. Neither
the compiler relation nor its active-list updates occur in this definition. -/
structure MorseRealization {n : ℕ} (d : SweepDiagram n) (word : List Morse.Event) : Prop where
  valid : d.Valid
  geometric_word : word=d.windows.flatMap (geometricEmission d.segments)
  reconstructs : gluedCarrier d.segments d.lower d.windows=spatialSlab d.segments d.lower d.upper

/-- Complete sweep correctness as a geometric Morse presentation: every
valid diagram has an operationally emitted word whose original spatial
pieces glue back to exactly the input relative diagram. -/
theorem valid_diagram_morse_realization {n : ℕ} (d : SweepDiagram n) (v : d.Valid) :
    ∃ word, SweepRun d.segments d.windows d.boundary d.boundary word ∧ MorseRealization d word := by
  obtain ⟨word,run⟩ := valid_diagram_compiles d v
  refine ⟨word,run,v,?_,?_⟩
  · exact run.geometric_word d.lower d.upper v.cells v.aligned
      (v.boundary_frontier _ (Or.inl rfl))
  · exact gluedCarrier_eq d.segments d.windows d.lower d.upper v.cells v.aligned

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.valid_diagram_morse_realization
