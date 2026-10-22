import JonesRec.SkeinUV.SlideAdmission
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Logic.Relation

/-! Recognition of the checked disk as a neighborhood of its actual core.
The PL library boundary is explicit in `Literature`. In particular its
recognition theorem is general collapse recognition, not the conclusion
for a generated slide polygon. See SLIDE_NEIGHBORHOOD_ASSUMPTIONS.md. -/
namespace JonesRec.SkeinUV.SlideNeighborhood
open SlidePolygon SlideAdmission
noncomputable section

def modelDisk : Set RP := {p | -1≤p.1 ∧ p.1≤1 ∧ -1≤p.2 ∧ p.2≤1}
def modelArc : Set RP := {p | -(1/2:ℝ)≤p.1 ∧ p.1≤1/2 ∧ p.2=0}

/-- A disk with a global planar chart (the PL Schoenflies normal form). -/
def IsDisk (D : Set RP) : Prop := ∃ h : RP ≃ₜ RP, h '' modelDisk=D

def PLDisk (D : Set RP) : Prop := IsDisk D ∧
  ∃ c : Chain, c.closed=true ∧ Simple c ∧ c.trace=frontier D

def PLArc (A : Set RP) : Prop :=
  ∃ c : Chain, c.closed=false ∧ Simple c ∧ c.trace=A

/-- An actual chart of the pair, rather than an unspecified validity flag. -/
def Regular (A D : Set RP) : Prop :=
  ∃ h : RP ≃ₜ RP, h '' modelArc=A ∧ h '' modelDisk=D

structure Motion (fixed source target : Set RP) where
  map : unitInterval → (RP ≃ₜ RP)
  continuous : Continuous (fun p : unitInterval × RP => map p.1 p.2)
  inverse_continuous : Continuous (fun p : unitInterval × RP => (map p.1).symm p.2)
  starts : ∀ x, map 0 x=x
  finishes : map 1 '' source=target
  fixes : ∀ t x, x∈fixed → map t x=x

/-- Standard PL facts used as explicit, user-authorized literature inputs.
`elementaryCollapse` denotes finite simplicial elementary collapse after
compatible subdivision. Its reflexive/transitive closure is constructed
in Lean, so collapse transitivity is not a further assumption. -/
structure Literature where
  elementaryCollapse : Set RP → Set RP → Prop
  jordan : ∀ c : Chain, c.closed=true → Simple c →
    ∃ D : Set RP, PLDisk D ∧ c.trace=frontier D ∧
      ∀ q : QP, cast q∉c.trace →
        (cast q∈interior D ↔ winding c.vertices q≠0)
  thin_neighborhood : ∀ A D, PLArc A → PLDisk D → A⊆interior D →
    ∃ N, PLDisk N ∧ Regular A N ∧ N⊆interior D
  annulus_collapse : ∀ D N, PLDisk D → PLDisk N → N⊆interior D →
    Relation.ReflTransGen elementaryCollapse D N
  regular_collapse : ∀ A N, PLArc A → Regular A N →
    Relation.ReflTransGen elementaryCollapse N A
  collapse_recognition : ∀ A D, PLArc A → PLDisk D → A⊆interior D →
    Relation.ReflTransGen elementaryCollapse D A → Regular A D
  uniqueness : ∀ A D N U, Regular A D → Regular A N → IsOpen U →
    D∪N⊆U → Nonempty (Motion (A∪Uᶜ) D N)

/-- The disk-to-neighborhood corollary. Neither a collapse of D onto A nor
the requested neighborhood chart is supplied by the caller. -/
theorem disk_regular (L : Literature) (A D : Set RP)
    (ha : PLArc A) (hd : PLDisk D) (hin : A⊆interior D) : Regular A D := by
  obtain ⟨N,hnd,hn,hnin⟩ := L.thin_neighborhood A D ha hd hin
  have h1 := L.annulus_collapse D N hd hnd hnin
  have h2 := L.regular_collapse A N ha hn
  exact L.collapse_recognition A D ha hd hin (h1.trans h2)

/-- Apply the corollary to the same core and boundary vertices checked by
the admission algorithm. The whole-core containment is proved from one
inside point, connectedness, and complete core/boundary separation. -/
theorem checked_polygon_regular (L : Literature) (d : Data) (h : Checked d) :
    ∃ D : Set RP, PLDisk D ∧ frontier D=d.loop.trace ∧
      d.arc.trace⊆interior D ∧ Regular d.arc.trace D := by
  have ha : PLArc d.arc.trace := ⟨d.arc,rfl,h.arc_simple,rfl⟩
  obtain ⟨D,hd,hbd,hw⟩ := L.jordan d.loop rfl h.loop_simple
  have hstart := h.start_mem
  have hout : cast (d.core.headD (0,0))∉d.loop.trace := by
    intro hm
    exact Set.disjoint_left.mp h.disjoint hstart hm
  have hin : cast (d.core.headD (0,0))∈interior D :=
    (hw _ hout).mpr h.winding
  have hdisjoint : Disjoint d.arc.trace (frontier D) := by
    simpa only [hbd] using h.disjoint
  have hall := connected_inside (open_trace_preconnected d.core) hdisjoint ⟨_,hstart,hin⟩
  exact ⟨D,hd,hbd.symm,hall,disk_regular L _ D ha hd hall⟩

/-- The same application supplies an isotopy fixing the actual core and
the complement of any prescribed open neighborhood of the candidate disk.
Cut marks on the moving boundary are transported, not incorrectly fixed. -/
theorem checked_polygon_relative (L : Literature) (d : Data) (h : Checked d) :
    ∃ D N : Set RP, frontier D=d.loop.trace ∧ Regular d.arc.trace D ∧
      Regular d.arc.trace N ∧ N⊆interior D ∧
      ∀ U : Set RP, IsOpen U → D⊆U →
        Nonempty (Motion (d.arc.trace∪Uᶜ) D N) := by
  obtain ⟨D,hd,hbd,hin,hr⟩ := checked_polygon_regular L d h
  have ha : PLArc d.arc.trace := ⟨d.arc,rfl,h.arc_simple,rfl⟩
  obtain ⟨N,_,hn,hnin⟩ := L.thin_neighborhood _ D ha hd hin
  refine ⟨D,N,hbd,hr,hn,hnin,?_⟩
  intro U hu hdu
  exact L.uniqueness _ D N U hr hn hu
    (Set.union_subset hdu ((hnin.trans interior_subset).trans hdu))

def markedSet (points : List QP) : Set RP := SlidePolygon.cast '' {q | q∈points}

/-- Zero winding and a checked absence of boundary contact keep each
protected marked point outside the entire candidate disk. -/
theorem checked_polygon_marked (L : Literature) (d : Data) (h : Checked d)
    (points : List QP) (hp : outsideCheck d points=true) :
    ∃ D N : Set RP, frontier D=d.loop.trace ∧ Regular d.arc.trace D ∧
      Regular d.arc.trace N ∧
      Nonempty (Motion (d.arc.trace ∪ markedSet points) D N) := by
  have ha : PLArc d.arc.trace := ⟨d.arc,rfl,h.arc_simple,rfl⟩
  obtain ⟨D,hd,hbd,hw⟩ := L.jordan d.loop rfl h.loop_simple
  have hstart := h.start_mem
  have hout : cast (d.core.headD (0,0))∉d.loop.trace :=
    fun hm => Set.disjoint_left.mp h.disjoint hstart hm
  have hin := (hw _ hout).mpr h.winding
  have hdisjoint : Disjoint d.arc.trace (frontier D) := by
    simpa only [hbd] using h.disjoint
  have hall := connected_inside (open_trace_preconnected d.core) hdisjoint ⟨_,hstart,hin⟩
  have hr := disk_regular L _ D ha hd hall
  have houtside : D⊆(markedSet points)ᶜ := by
    intro p hpd
    rintro ⟨q,hq,rfl⟩
    have hq' := of_decide_eq_true hp q hq
    have hn := pointCheck_sound _ q hq'.1
    have hni : cast q∉interior D := by
      intro hi
      exact (hw q hn).mp hi (by simpa [Data.loop] using hq'.2)
    have hf : cast q∈frontier D := ⟨subset_closure hpd,hni⟩
    exact hn (hbd.symm ▸ hf)
  obtain ⟨N,_,hn,hnin⟩ := L.thin_neighborhood _ D ha hd hall
  have hopen : IsOpen (markedSet points)ᶜ :=
    ((points.finite_toSet.image SlidePolygon.cast).isClosed).isOpen_compl
  obtain ⟨H⟩ := L.uniqueness _ D N (markedSet points)ᶜ hr hn hopen
    (Set.union_subset houtside ((hnin.trans interior_subset).trans houtside))
  refine ⟨D,N,hbd.symm,hr,hn,⟨?_⟩⟩
  simpa only [compl_compl] using H

end
end JonesRec.SkeinUV.SlideNeighborhood
#print axioms JonesRec.SkeinUV.SlideNeighborhood.disk_regular
#print axioms JonesRec.SkeinUV.SlideNeighborhood.checked_polygon_regular
#print axioms JonesRec.SkeinUV.SlideNeighborhood.checked_polygon_relative
#print axioms JonesRec.SkeinUV.SlideNeighborhood.checked_polygon_marked
