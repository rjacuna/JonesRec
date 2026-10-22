import JonesRec.SkeinUV.SlidePolygon
import Mathlib.Topology.Connected.Basic

/-! Finite polygon admission and its geometric consequences. No disk,
regular-neighborhood witness, or isotopy is part of the admission data. -/
namespace JonesRec.SkeinUV.SlideAdmission
open SlidePolygon
noncomputable section

structure Chain where
  vertices : List QP
  closed : Bool

def Chain.count (c : Chain) : ℕ :=
  if c.closed then c.vertices.length else c.vertices.length-1

def Chain.edge (c : Chain) (i : Fin c.count) : QP × QP :=
  (c.vertices.getD i.val (0,0),
   c.vertices.getD (if c.closed then (i.val+1)%c.vertices.length else i.val+1) (0,0))

def Chain.adjacent (c : Chain) (i j : Fin c.count) : Prop :=
  i=j ∨ i.val+1=j.val ∨ j.val+1=i.val ∨
    (c.closed=true ∧ ((i.val=0 ∧ j.val+1=c.count) ∨ (j.val=0 ∧ i.val+1=c.count)))

instance (c : Chain) (i j : Fin c.count) : Decidable (c.adjacent i j) := by
  unfold Chain.adjacent
  infer_instance

def Chain.corner (c : Chain) (i : Fin c.vertices.length) : Prop :=
  let p := c.vertices.getD i.val (0,0)
  let a := c.vertices.getD ((i.val+c.vertices.length-1)%c.vertices.length) (0,0)
  let b := c.vertices.getD ((i.val+1)%c.vertices.length) (0,0)
  let u := sub a p
  let v := sub b p
  u.1*v.2-u.2*v.1 ≠ 0 ∨ dot u v < 0

instance (c : Chain) (i : Fin c.vertices.length) : Decidable (c.corner i) := by
  unfold Chain.corner
  infer_instance

def Chain.trace (c : Chain) : Set RP :=
  {p | ∃ i : Fin c.count, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    along (c.edge i).1 (c.edge i).2 s=p}

/-- The geometric simplicity hypotheses for polygonal arc/Jordan recognition.
The corner condition excludes overlapping incident edges. -/
structure Simple (c : Chain) : Prop where
  length : (if c.closed then 3 else 2) ≤ c.vertices.length
  nonzero : ∀ i : Fin c.count, (c.edge i).1 ≠ (c.edge i).2
  corners : ∀ i : Fin c.vertices.length,
    c.closed=true ∨ (0 < i.val ∧ i.val+1 < c.vertices.length) → c.corner i
  separated : ∀ i j : Fin c.count, ¬c.adjacent i j → ∀ s t : ℝ,
    0 ≤ s ∧ s ≤ 1 → 0 ≤ t ∧ t ≤ 1 →
    along (c.edge i).1 (c.edge i).2 s ≠ along (c.edge j).1 (c.edge j).2 t

def Chain.check (c : Chain) : Bool := decide (
  (if c.closed then 3 else 2) ≤ c.vertices.length ∧
  (∀ i : Fin c.count, (c.edge i).1 ≠ (c.edge i).2) ∧
  (∀ i : Fin c.vertices.length,
    c.closed=true ∨ (0 < i.val ∧ i.val+1 < c.vertices.length) → c.corner i) ∧
  (∀ i j : Fin c.count, ¬c.adjacent i j →
    separated (c.edge i).1 (c.edge i).2 (c.edge j).1 (c.edge j).2=true))

theorem Chain.simple_of_check (c : Chain) (h : c.check=true) : Simple c := by
  have h' := of_decide_eq_true h
  refine ⟨h'.1,h'.2.1,h'.2.2.1,?_⟩
  intro i j hn s t hs ht
  exact separated_sound _ _ _ _ (h'.2.2.2 i j hn) s t hs ht

def disjointCheck (a b : Chain) : Bool := decide (
  ∀ i : Fin a.count, ∀ j : Fin b.count,
    separated (a.edge i).1 (a.edge i).2 (b.edge j).1 (b.edge j).2=true)

theorem disjoint_of_check (a b : Chain) (h : disjointCheck a b=true) :
    Disjoint a.trace b.trace := by
  have hh := of_decide_eq_true h
  apply Set.disjoint_left.mpr
  rintro p ⟨i,s,hs0,hs1,he⟩ ⟨j,t,ht0,ht1,hf⟩
  exact separated_sound _ _ _ _ (hh i j) s t ⟨hs0,hs1⟩ ⟨ht0,ht1⟩ (he.trans hf.symm)

def pointCheck (c : Chain) (q : QP) : Bool := decide (
  ∀ i : Fin c.count, separated (c.edge i).1 (c.edge i).2 q q=true)

theorem pointCheck_sound (c : Chain) (q : QP) (h : pointCheck c q=true) :
    cast q∉c.trace := by
  rintro ⟨i,s,h0,h1,he⟩
  have hn := separated_sound _ _ _ _ (of_decide_eq_true h i) s 0
    ⟨h0,h1⟩ (by constructor <;> norm_num)
  apply hn
  simpa [along,SlidePolygon.cast] using he

structure Data where
  core : List QP
  boundary : List QP

def Data.arc (d : Data) : Chain := ⟨d.core,false⟩
def Data.loop (d : Data) : Chain := ⟨d.boundary,true⟩

def Data.check (d : Data) : Bool :=
  d.arc.check && d.loop.check && disjointCheck d.arc d.loop &&
    decide (winding d.boundary (d.core.headD (0,0)) ≠ 0)

def outsideCheck (d : Data) (points : List QP) : Bool := decide (
  ∀ q∈points, pointCheck d.loop q=true ∧ winding d.boundary q=0)

structure Checked (d : Data) : Prop where
  accepted : d.check=true

theorem Checked.arc_simple {d : Data} (h : Checked d) : Simple d.arc := by
  have hh := h.accepted
  simp only [Data.check,Bool.and_eq_true] at hh
  exact d.arc.simple_of_check hh.1.1.1

theorem Checked.loop_simple {d : Data} (h : Checked d) : Simple d.loop := by
  have hh := h.accepted
  simp only [Data.check,Bool.and_eq_true] at hh
  exact d.loop.simple_of_check hh.1.1.2

theorem Checked.disjoint {d : Data} (h : Checked d) : Disjoint d.arc.trace d.loop.trace := by
  have hh := h.accepted
  simp only [Data.check,Bool.and_eq_true] at hh
  exact disjoint_of_check _ _ hh.1.2

theorem Checked.winding {d : Data} (h : Checked d) :
    winding d.boundary (d.core.headD (0,0)) ≠ 0 := by
  have hh := h.accepted
  simp only [Data.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.2

theorem Checked.start_mem {d : Data} (h : Checked d) :
    cast (d.core.headD (0,0)) ∈ d.arc.trace := by
  have hl : 2 ≤ d.core.length := h.arc_simple.length
  have hc : 0 < d.arc.count := by simp [Data.arc,Chain.count]; omega
  refine ⟨⟨0,hc⟩,0,by norm_num,by norm_num,?_⟩
  cases he : d.core with
  | nil => simp [he] at hl
  | cons a tail => simp [Chain.edge,Data.arc,along,SlidePolygon.cast,he]

def openEdgeTrace (v : List QP) (i : ℕ) : Set RP :=
  (fun t : ℝ => along (v.getD i (0,0)) (v.getD (i+1) (0,0)) t) '' Set.Icc 0 1

theorem openEdgeTrace_preconnected (v : List QP) (i : ℕ) :
    IsPreconnected (openEdgeTrace v i) := by
  apply isPreconnected_Icc.image
  apply Continuous.continuousOn
  unfold along
  fun_prop

theorem openEdgeTrace_meet (v : List QP) (i : ℕ) :
    (openEdgeTrace v i ∩ openEdgeTrace v (i+1)).Nonempty := by
  refine ⟨cast (v.getD (i+1) (0,0)),?_,?_⟩
  · exact ⟨1,by norm_num,by simp [along,SlidePolygon.cast]⟩
  · exact ⟨0,by norm_num,by simp [along,SlidePolygon.cast]⟩

theorem open_trace_eq (v : List QP) :
    (Chain.mk v false).trace = ⋃ i ∈ Set.Iio (v.length-1), openEdgeTrace v i := by
  ext p
  constructor
  · rintro ⟨i,s,h0,h1,he⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i.val,Set.mem_iUnion.mpr ⟨i.isLt,?_⟩⟩
    exact ⟨s,⟨h0,h1⟩,by simpa [Chain.edge] using he⟩
  · intro hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hi,hs⟩ := Set.mem_iUnion.mp hi
    obtain ⟨s,⟨h0,h1⟩,he⟩ := hs
    exact ⟨⟨i,hi⟩,s,h0,h1,by simpa [Chain.edge] using he⟩

theorem open_trace_preconnected (v : List QP) :
    IsPreconnected (Chain.mk v false).trace := by
  rw [open_trace_eq]
  apply IsPreconnected.biUnion_of_chain Set.ordConnected_Iio
  · intro i _
    exact openEdgeTrace_preconnected v i
  · intro i _ _
    exact openEdgeTrace_meet v i

/-- A connected core disjoint from the boundary cannot leave the disk's
interior after entering it. This uses ordinary connectedness, not sampling. -/
theorem connected_inside {A D : Set RP} (ha : IsPreconnected A)
    (hd : Disjoint A (frontier D)) (hx : (A∩interior D).Nonempty) :
    A⊆interior D := by
  have hs : A⊆interior D ∪ (closure D)ᶜ := by
    intro x hxa
    by_cases hi : x∈interior D
    · exact Or.inl hi
    · right
      intro hc
      have hf : x∈frontier D := by exact ⟨hc,hi⟩
      exact Set.disjoint_left.mp hd hxa hf
  have hu : Disjoint (interior D) (closure D)ᶜ :=
    Set.disjoint_left.mpr (fun _ hi hc => hc (interior_subset_closure hi))
  rcases ha.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hu hs with h|h
  · exact h
  · obtain ⟨x,hxa,hxi⟩ := hx
    exact False.elim (h hxa (interior_subset_closure hxi))

end
end JonesRec.SkeinUV.SlideAdmission
#print axioms JonesRec.SkeinUV.SlideAdmission.connected_inside
#print axioms JonesRec.SkeinUV.SlideAdmission.Chain.simple_of_check
