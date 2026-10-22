import JonesRec.SkeinUV.AffineFullFusion
import JonesRec.SkeinUV.ProducerSupportKeys

namespace JonesRec.SkeinUV.Producer.Affine
open FusionLayout
noncomputable section
variable {K : Type*} [Field K]

theorem fusion_rows_nonnegative
    (co : Label → Label → Label → Label → Label → Label → K)
    (u b y : Label) (steps : List (Label × Label)) (row : List Label × K)
    (hr : row∈FusionRecursion.rows geometry.candidates co u b y steps) :
    ∀ l∈row.1, l.LexNonnegative := by
  induction steps generalizing b y row with
  | nil => simp [FusionRecursion.rows] at hr; subst row; simp
  | cons edge steps ih =>
    obtain ⟨e,he,next,hn,rfl⟩ := (by
      simpa only [FusionRecursion.rows,List.mem_flatMap,List.mem_map] using hr)
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact (admissible_nonnegative _ _ _ (candidate_admissible _ _ _ _ _ he).1).2.2
    · exact ih _ _ _ hn l hl

/-- All output keys of complete fusion are nonnegative affine labels. This
is derived even for zero-weight rows, so sparse cancellation cannot hide it. -/
theorem fuse_nonnegative (scalars : Scalars Label K) (root : Label) (cs ns : List Label)
    (position count : ℕ) (valid : Valid root cs ns)
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length)
    (row : List Label × K) (member : row∈Producer.fuse geometry scalars cs position count [(ns,1)]) :
    ∀ l∈row.1, l.LexNonnegative := by
  have hlen : ns.length+1=cs.length := by
    cases valid with
    | empty => simp at shape; omega
    | cons _ chain => simpa using congrArg Nat.succ chain.length.symm
  obtain ⟨s,hc,hn,hp,hs⟩ := FusionLayout.exists_of_lengths cs ns position count shape.1 shape.2.1 shape.2.2 hlen
  have hv : Valid root s.colors s.state := by simpa [hc,hn] using valid
  rw [← hc,← hn,← hp,← hs,Producer.fuse_layout] at member
  obtain ⟨next,hnxt,rfl⟩ := List.mem_map.mp member
  have hnn := hv.nonnegative
  have hext : ∀ l∈s.pre.map Prod.snd++s.terminal::s.suffix.map Prod.snd, l.LexNonnegative := by
    intro l hl
    apply hnn l
    simp only [FusionLayout.state,List.mem_append,List.mem_cons] at hl ⊢
    tauto
  intro l hl
  simp only [List.mem_append,List.mem_cons] at hl
  rcases hl with (hl | hl) | hl
  · exact hext l (List.mem_append_left _ hl)
  · exact fusion_rows_nonnegative _ _ _ _ _ _ hnxt l hl
  · exact hext l (List.mem_append_right _ (List.mem_cons.mpr hl))

/-- The same support property for an arbitrary finite input frontier. -/
theorem fuse_frontier_nonnegative (scalars : Scalars Label K) (root : Label) (cs : List Label)
    (position count : ℕ) (paths : Paths Label K)
    (valid : ∀ row∈paths, Valid root cs row.1)
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length)
    (row : List Label × K) (member : row∈Producer.fuse geometry scalars cs position count paths) :
    ∀ l∈row.1, l.LexNonnegative := by
  obtain ⟨source,hsource,dest,hdest,rfl⟩ := (by
    simpa only [Producer.fuse,List.mem_flatMap,List.mem_map] using member)
  have keys := Producer.fuse_keys geometry scalars scalars cs position count [(source.1,source.2)] [(source.1,1)] rfl
  have hm : (FuseLocal.join ((FuseLocal.split (position-1) (count-1) source.1).1,dest.1),dest.2)∈
      Producer.fuse geometry scalars cs position count [(source.1,source.2)] := by
    simpa only [Producer.fuse,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] using
      (show ∃ d∈Producer.fusionStages geometry scalars (cs.headD geometry.zero) ((cs.drop position).take count)
        (FuseLocal.split (position-1) (count-1) source.1).1 (List.range (count-1))
        [((FuseLocal.split (position-1) (count-1) source.1).2,source.2)],
        (FuseLocal.join ((FuseLocal.split (position-1) (count-1) source.1).1,d.1),d.2)=
          (FuseLocal.join ((FuseLocal.split (position-1) (count-1) source.1).1,dest.1),dest.2)
      from ⟨dest,hdest,rfl⟩)
  have hk := keys ▸ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  obtain ⟨other,ho,heq⟩ := List.mem_map.mp hk
  rw [← heq]
  exact fuse_nonnegative scalars root cs source.1 position count (valid source hsource) shape other ho

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.fuse_frontier_nonnegative
