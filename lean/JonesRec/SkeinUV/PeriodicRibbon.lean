import JonesRec.SkeinUV.CylinderBoundary
import JonesRec.SkeinUV.SlideNeighborhood

/-! Finite periodic separation implies injectivity on the whole disk.
The only additional planar literature input is the Jordan nesting lemma. -/
namespace JonesRec.SkeinUV.PeriodicRibbon
open SlidePolygon SlideAdmission SlideNeighborhood
noncomputable section

def deck (n : ℤ) : RP ≃ₜ RP where
  toFun p := (p.1,p.2+6*n)
  invFun p := (p.1,p.2-6*n)
  left_inv := by intro p; ext <;> dsimp <;> ring
  right_inv := by intro p; ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def qdeck (n : ℤ) (p : QP) : QP := (p.1,p.2+6*n)

theorem along_deck (a b : QP) (n : ℤ) (t : ℝ) :
    along (qdeck n a) (qdeck n b) t=deck n (along a b t) := by
  ext <;> simp [along,qdeck,deck] <;> ring

/-- Bounds and finitely many positive translates; negative translates follow
by symmetry, and all farther translates follow from the height bound. -/
def check (c : Chain) (lo hi : ℚ) (N : ℕ) : Bool := decide (
  hi-lo < 6*(N+1) ∧
  (∀ i : Fin c.count, lo≤(c.edge i).1.2 ∧ (c.edge i).1.2≤hi ∧
    lo≤(c.edge i).2.2 ∧ (c.edge i).2.2≤hi) ∧
  (∀ k : Fin (N+1), 0<k.val → ∀ i j : Fin c.count,
    separated (c.edge i).1 (c.edge i).2
      (qdeck k.val (c.edge j).1) (qdeck k.val (c.edge j).2)=true))

theorem trace_bounds (c : Chain) (lo hi : ℚ) (N : ℕ) (h : check c lo hi N=true)
    {p : RP} (hp : p∈c.trace) : (lo:ℝ)≤p.2 ∧ p.2≤hi := by
  obtain ⟨i,t,h0,h1,rfl⟩ := hp
  have he := (of_decide_eq_true h).2.1 i
  have ha : (lo:ℝ)≤((c.edge i).1.2:ℝ) ∧ ((c.edge i).1.2:ℝ)≤hi := by exact_mod_cast (show lo≤(c.edge i).1.2 ∧ (c.edge i).1.2≤hi from ⟨he.1,he.2.1⟩)
  have hb : (lo:ℝ)≤((c.edge i).2.2:ℝ) ∧ ((c.edge i).2.2:ℝ)≤hi := by exact_mod_cast (show lo≤(c.edge i).2.2 ∧ (c.edge i).2.2≤hi from he.2.2)
  exact SlideBasis.convex_bounds _ _ _ _ _ ha hb ⟨h0,h1⟩

theorem positive_separated (c : Chain) (lo hi : ℚ) (N : ℕ)
    (h : check c lo hi N=true) (k : ℕ) (hk : 0<k) :
    Disjoint c.trace (deck k '' c.trace) := by
  apply Set.disjoint_left.mpr
  rintro p hp ⟨q,hq,he⟩
  by_cases hn : k≤N
  · obtain ⟨i,t,ht0,ht1,hi⟩ := hp
    obtain ⟨j,s,hs0,hs1,hj⟩ := hq
    have hc := (of_decide_eq_true h).2.2 ⟨k,by omega⟩ hk i j
    have hd := separated_sound _ _ _ _ hc t s ⟨ht0,ht1⟩ ⟨hs0,hs1⟩
    rw [along_deck] at hd
    exact hd (hi.trans (he.symm.trans (congrArg (deck k) hj.symm)))
  · have hp' := trace_bounds c lo hi N h hp
    have hq' := trace_bounds c lo hi N h hq
    have hb : (hi:ℝ)-lo < 6*((N:ℝ)+1) := by exact_mod_cast (of_decide_eq_true h).1
    have hk' : (N:ℝ)+1≤k := by exact_mod_cast (show N+1≤k by omega)
    have hy := congrArg Prod.snd he
    change q.2+6*(k:ℝ)=p.2 at hy
    linarith

theorem all_separated (c : Chain) (lo hi : ℚ) (N : ℕ)
    (h : check c lo hi N=true) (n : ℤ) (hn : n≠0) :
    Disjoint c.trace (deck n '' c.trace) := by
  by_cases hnpos : 0<n
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hnpos.le
    exact positive_separated c lo hi N h k (by omega)
  · have hm : 0< -n := by omega
    obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hm.le
    have hd := positive_separated c lo hi N h k (by omega)
    apply Set.disjoint_left.mpr
    rintro p hp ⟨q,hq,he⟩
    apply Set.disjoint_left.mp hd hq
    refine ⟨p,hp,?_⟩
    rw [←he]
    have hkreal : -(n:ℝ)=(k:ℝ) := by exact_mod_cast hk
    ext <;> dsimp [deck] <;> push_cast <;> nlinarith

/-- General Jordan consequence: disks with disjoint boundaries are disjoint
or nested. This is not an assumption of injectivity of the checked disk. -/
structure JordanNesting where
  nested : ∀ D E : Set RP, IsDisk D → IsDisk E →
    Disjoint (frontier D) (frontier E) → Disjoint D E ∨ D⊆E ∨ E⊆D

theorem disk_compact {D : Set RP} (h : IsDisk D) : IsCompact D := by
  obtain ⟨f,rfl⟩ := h
  have hc : IsCompact modelDisk := by
    have he : modelDisk=Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1 := by
      ext p; simp only [modelDisk,Set.mem_setOf_eq,Set.mem_prod,Set.mem_Icc]; tauto
    rw [he]
    exact isCompact_Icc.prod isCompact_Icc
  exact hc.image f.continuous

theorem disk_nonempty {D : Set RP} (h : IsDisk D) : D.Nonempty := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f (0,0),Set.mem_image_of_mem f (by norm_num [modelDisk])⟩

theorem translated_disk {D : Set RP} (h : IsDisk D) (n : ℤ) :
    IsDisk (deck n '' D) := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨f.trans (deck n),by rw [Set.image_image]; rfl⟩

/-- A nonzero translation cannot be contained in its compact source. -/
theorem no_translation_subset {D : Set RP} (hc : IsCompact D) (hne : D.Nonempty)
    (n : ℤ) (hn : n≠0) : ¬deck n '' D⊆D := by
  intro h
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hne continuous_snd.continuousOn
  have ha' := hmin (h (Set.mem_image_of_mem (deck n) ha))
  have hb' := hmax (h (Set.mem_image_of_mem (deck n) hb))
  change a.2≤a.2+6*(n:ℝ) at ha'
  change b.2+6*(n:ℝ)≤b.2 at hb'
  have : (n:ℝ)=0 := by linarith
  exact hn (by exact_mod_cast this)

theorem no_subset_translation {D : Set RP} (hc : IsCompact D) (hne : D.Nonempty)
    (n : ℤ) (hn : n≠0) : ¬D⊆deck n '' D := by
  intro h
  apply no_translation_subset hc hne (-n) (by omega)
  rintro p ⟨q,hq,rfl⟩
  obtain ⟨r,hr,he⟩ := h hq
  have he' : deck (-n) q=r := by rw [←he]; ext <;> dsimp [deck] <;> push_cast <;> ring
  exact he' ▸ hr

theorem disk_separated (J : JordanNesting) (c : Chain) (lo hi : ℚ) (N : ℕ)
    (h : check c lo hi N=true) {D : Set RP} (hd : IsDisk D)
    (hb : frontier D=c.trace) (n : ℤ) (hn : n≠0) : Disjoint D (deck n '' D) := by
  have hf : frontier (deck n '' D)=deck n '' frontier D := (deck n).image_frontier D |>.symm
  have hs : Disjoint (frontier D) (frontier (deck n '' D)) := by
    rw [hf,hb]
    exact all_separated c lo hi N h n hn
  rcases J.nested D (deck n '' D) hd (translated_disk hd n) hs with h|h|h
  · exact h
  · exact False.elim (no_subset_translation (disk_compact hd) (disk_nonempty hd) n hn h)
  · exact False.elim (no_translation_subset (disk_compact hd) (disk_nonempty hd) n hn h)

def quotientMap (p : RP) : ℝ × CylinderBoundary.Circle := (p.1,(p.2 : CylinderBoundary.Circle))

/-- All points of the checked disk inject into the cylinder. -/
theorem quotient_injOn (J : JordanNesting) (c : Chain) (lo hi : ℚ) (N : ℕ)
    (h : check c lo hi N=true) {D : Set RP} (hd : IsDisk D)
    (hb : frontier D=c.trace) : Set.InjOn quotientMap D := by
  intro p hp q hq he
  have hx := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change (p.2 : CylinderBoundary.Circle)=(q.2 : CylinderBoundary.Circle) at hs
  have hz : ((p.2-q.2 : ℝ) : CylinderBoundary.Circle)=0 := by
    rw [AddCircle.coe_sub,hs,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p := (6:ℝ))).mp hz
  by_cases h0 : n=0
  · subst n
    simp only [zero_zsmul] at hn
    exact Prod.ext hx (by linarith)
  · have hdj := disk_separated J c lo hi N h hd hb n h0
    apply False.elim
    apply Set.disjoint_left.mp hdj hp
    refine ⟨q,hq,?_⟩
    ext
    · exact hx.symm
    · change q.2+6*(n:ℝ)=p.2
      simp only [zsmul_eq_mul] at hn
      linarith

/-- The transported marked disk/core pair on the rectangular boundary. -/
def boundaryMap : RP → ℝ × CylinderBoundary.Perimeter :=
  CylinderBoundary.transport ∘ quotientMap

theorem checked_boundary_injOn (L : Literature) (J : JordanNesting)
    (d : Data) (h : Checked d) (lo hi : ℚ) (N : ℕ)
    (hp : check d.loop lo hi N=true) :
    ∃ D : Set RP, Regular d.arc.trace D ∧ d.arc.trace⊆D ∧
      frontier D=d.loop.trace ∧ Set.InjOn boundaryMap D := by
  obtain ⟨D,hd,hb,ha,hr⟩ := checked_polygon_regular L d h
  refine ⟨D,hr,ha.trans interior_subset,hb,?_⟩
  intro p hpd q hqd he
  exact quotient_injOn J d.loop lo hi N hp hd.1 hb hpd hqd
    (CylinderBoundary.transport.injective he)

theorem boundaryMap_continuous : Continuous boundaryMap := by
  apply CylinderBoundary.transport.continuous.comp
  exact continuous_fst.prodMk ((AddCircle.continuous_mk' (6:ℝ)).comp continuous_snd)

/-- A genuine homeomorphism of the entire disk onto its boundary-surface
image. Compactness upgrades the checked injectivity to an embedding. -/
def diskTransport (D : Set RP) (hd : IsDisk D) (hi : Set.InjOn boundaryMap D) :
    D ≃ₜ (boundaryMap '' D) := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (disk_compact hd)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn boundaryMap D hi)
    ((boundaryMap_continuous.comp continuous_subtype_val).subtype_mk _)

/-- The same homeomorphism transports the marked core as part of the pair. -/
theorem diskTransport_core (D A : Set RP) (hd : IsDisk D)
    (hi : Set.InjOn boundaryMap D) (ha : A⊆D) :
    (fun p : D => ((diskTransport D hd hi p : boundaryMap '' D) :
      ℝ × CylinderBoundary.Perimeter)) '' {p : D | (p:RP)∈A} = boundaryMap '' A := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.val,hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨q,ha hq⟩,hq,rfl⟩


/-- Complete transport conclusion for an accepted production polygon:
an embedded image of the full disk with the actual core carried along. -/
theorem checked_boundary_transport (L : Literature) (J : JordanNesting)
    (d : Data) (h : Checked d) (lo hi : ℚ) (N : ℕ)
    (hp : check d.loop lo hi N=true) :
    ∃ D : Set RP, Regular d.arc.trace D ∧ d.arc.trace⊆D ∧
      frontier D=d.loop.trace ∧
      ∃ f : D ≃ₜ (boundaryMap '' D),
        (∀ x : D, (f x).val=boundaryMap x.val) ∧
        (fun x : D => (f x).val) '' {x : D | x.val∈d.arc.trace} =
          boundaryMap '' d.arc.trace := by
  obtain ⟨D,hr,ha,hb,hi⟩ := checked_boundary_injOn L J d h lo hi N hp
  have hd : IsDisk D := by
    obtain ⟨f,_,hf⟩ := hr
    exact ⟨f,hf⟩
  exact ⟨D,hr,ha,hb,diskTransport D hd hi,fun _ => rfl,
    diskTransport_core D d.arc.trace hd hi ha⟩

end
end JonesRec.SkeinUV.PeriodicRibbon
#print axioms JonesRec.SkeinUV.PeriodicRibbon.checked_boundary_injOn

#print axioms JonesRec.SkeinUV.PeriodicRibbon.diskTransport

#print axioms JonesRec.SkeinUV.PeriodicRibbon.checked_boundary_transport
