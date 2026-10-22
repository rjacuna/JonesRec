import JonesRec.SkeinUV.SweepCompiler

/-! The complete finite sweep induction. Validity contains only geometry,
incidence, ordering of heights, and geometric boundary conditions. Neither a
successful execution nor any intermediate active list is part of validity. -/
namespace JonesRec.SkeinUV.Projection
open SweepWindow

/-- Adjacent event windows share their regular cut height. -/
def Aligned {n : ℕ} : ℚ → List (SweepWindow n) → ℚ → Prop
  | lo, [], hi => lo=hi
  | lo, w::ws, hi => w.lower=lo ∧ Aligned w.upper ws hi

/-- Literal operational execution, including its emitted word. -/
inductive SweepRun {n : ℕ} (segments : Fin n → Segment) :
    List (SweepWindow n) → List (Fin n) → List (Fin n) → List Morse.Event → Prop where
  | nil (active : List (Fin n)) : SweepRun segments [] active active []
  | cons {w ws before middle after head tail}
      (step : SweepStep segments w before middle head)
      (rest : SweepRun segments ws middle after tail) :
      SweepRun segments (w::ws) before after (head++tail)

/-- Strong induction over the entire event list, constructing the execution
and proving the final geometric frontier at the same time. -/
theorem sweep_total {n : ℕ} (segments : Fin n → Segment) (windows : List (SweepWindow n))
    (lo hi : ℚ) (hv : ∀ w∈windows, Valid segments w) (halign : Aligned lo windows hi)
    (before : List (Fin n)) (hf : FrontierAt segments before lo) :
    ∃ after word, SweepRun segments windows before after word ∧ FrontierAt segments after hi := by
  induction windows generalizing lo before with
  | nil =>
    dsimp [Aligned] at halign
    subst hi
    exact ⟨before,[],SweepRun.nil before,hf⟩
  | cons w ws ih =>
    obtain ⟨hlo,htail⟩ := halign
    have v := hv w (by simp)
    have hbefore : FrontierAt segments before w.lower := by simpa [hlo] using hf
    obtain ⟨middle,head,hstep⟩ := valid_has_step v before hbefore
    have hmiddle := hstep.frontier v hbefore
    obtain ⟨after,tail,hrun,hafter⟩ := ih w.upper
      (fun w hw => hv w (by simp [hw])) htail middle hmiddle
    exact ⟨after,head++tail,SweepRun.cons hstep hrun,hafter⟩

/-- Frontier preservation for every operational execution, independently of
how its list decompositions were found. -/
theorem SweepRun.frontier {n : ℕ} {segments : Fin n → Segment}
    {windows : List (SweepWindow n)} {before after : List (Fin n)} {word : List Morse.Event}
    (run : SweepRun segments windows before after word) (lo hi : ℚ)
    (hv : ∀ w∈windows, Valid segments w) (halign : Aligned lo windows hi)
    (hf : FrontierAt segments before lo) : FrontierAt segments after hi := by
  induction run generalizing lo with
  | nil active => simpa [Aligned] using halign ▸ hf
  | @cons w ws before middle after head tail step rest ih =>
    obtain ⟨hlo,htail⟩ := halign
    apply ih w.upper (fun w hw => hv w (by simp [hw])) htail
    exact step.frontier (hv w (by simp)) (by simpa [hlo] using hf)

structure SweepDiagram (n : ℕ) where
  segments : Fin n → Segment
  windows : List (SweepWindow n)
  lower : ℚ
  upper : ℚ
  leftPuncture : Fin n
  rightPuncture : Fin n

namespace SweepDiagram
variable {n : ℕ}

/-- The fixed open strands retain their physical x/y coordinates. -/
def FixedAt (s : Segment) (x lo hi : ℚ) : Prop :=
  s.start.1=x ∧ s.finish.1=x ∧ s.start.2.1=1 ∧ s.finish.2.1=1 ∧
    s.start.2.2<lo ∧ hi<s.finish.2.2

/-- Pure geometric admission for a complete relative polygonal diagram.
The closed components are the remaining segments; their incidence at every
vertex is checked in the isolated event windows. -/
structure Valid (d : SweepDiagram n) : Prop where
  height_order : d.lower≤d.upper
  cells : ∀ w∈d.windows, SweepWindow.Valid d.segments w
  aligned : Aligned d.lower d.windows d.upper
  punctures_distinct : d.leftPuncture≠d.rightPuncture
  left_fixed : FixedAt (d.segments d.leftPuncture) 1 d.lower d.upper
  right_fixed : FixedAt (d.segments d.rightPuncture) 5 d.lower d.upper
  moving_bounds : ∀ i, i≠d.leftPuncture → i≠d.rightPuncture →
    d.lower < min (d.segments i).start.2.2 (d.segments i).finish.2.2 ∧
      max (d.segments i).start.2.2 (d.segments i).finish.2.2 < d.upper

def boundary (d : SweepDiagram n) := [d.leftPuncture,d.rightPuncture]

 theorem fixed_active {s : Segment} {x lo hi z : ℚ} (hf : FixedAt s x lo hi)
    (hz : lo≤z ∧ z≤hi) : activeAt s z := by
  obtain ⟨_,_,_,_,hl,hh⟩ := hf
  have hs : s.start.2.2<s.finish.2.2 := lt_of_lt_of_le (lt_of_lt_of_le hl hz.1)
    (le_trans hz.2 hh.le)
  simpa [activeAt,min_eq_left hs.le,max_eq_right hs.le] using
    And.intro (lt_of_lt_of_le hl hz.1) (lt_of_le_of_lt hz.2 hh)

 theorem fixed_x {s : Segment} {x lo hi : ℚ} (hf : FixedAt s x lo hi) (z : ℚ) :
    (xLine s.start s.finish).at z=x := by
  obtain ⟨ha,hb,_⟩ := hf
  simp [xLine,HeightLine.at,ha,hb]

 theorem Valid.boundary_frontier {d : SweepDiagram n} (v : Valid d) (z : ℚ)
    (hz : z=d.lower ∨ z=d.upper) : FrontierAt d.segments d.boundary z := by
  have hzrange : d.lower≤z ∧ z≤d.upper := by
    rcases hz with rfl|rfl
    · exact ⟨le_rfl,v.height_order⟩
    · exact ⟨v.height_order,le_rfl⟩
  refine ⟨by simp [boundary,v.punctures_distinct],?_,?_⟩
  · intro i
    by_cases hl : i=d.leftPuncture
    · subst i
      simp only [boundary,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,true_or,true_iff]
      exact fixed_active v.left_fixed hzrange
    · by_cases hr : i=d.rightPuncture
      · subst i
        simp only [boundary,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,or_true,true_iff]
        exact fixed_active v.right_fixed hzrange
      · have hb := v.moving_bounds i hl hr
        simp only [boundary,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,hl,hr,false_or,false_iff]
        intro ha
        rcases hz with rfl|rfl
        · linarith [ha.1,hb.1]
        · linarith [ha.2,hb.2]
  · have hx := fixed_x v.left_fixed z
    have hy := fixed_x v.right_fixed z
    simp [boundary,hx,hy]

end SweepDiagram

/-- Geometric frontiers have a unique ordered list of labels. -/
theorem frontier_unique {n : ℕ} {segments : Fin n → Segment} {left right : List (Fin n)} {z : ℚ}
    (hl : FrontierAt segments left z) (hr : FrontierAt segments right z) : left=right := by
  have hp : left.Perm right := (List.perm_ext_iff_of_nodup hl.1 hr.1).mpr
    (fun i => (hl.2.1 i).trans (hr.2.1 i).symm)
  apply hp.eq_of_pairwise (le:=fun i j => (lines segments i).at z<(lines segments j).at z)
    (fun i j _ _ hij hji => (lt_asymm hij hji).elim) hl.2.2 hr.2.2

/-- Every geometrically valid diagram admits a complete sweep from the two
fixed punctures back to those same punctures. No trace, intermediate frontier,
compiler success or preservation theorem is supplied by the caller. -/
theorem valid_diagram_compiles {n : ℕ} (d : SweepDiagram n) (v : d.Valid) :
    ∃ word, SweepRun d.segments d.windows d.boundary d.boundary word := by
  obtain ⟨after,word,run,hfinal⟩ := sweep_total d.segments d.windows d.lower d.upper
    v.cells v.aligned d.boundary (v.boundary_frontier _ (Or.inl rfl))
  have he := frontier_unique hfinal (v.boundary_frontier _ (Or.inr rfl))
  subst after
  exact ⟨word,run⟩

end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.sweep_total
#print axioms JonesRec.SkeinUV.Projection.valid_diagram_compiles
