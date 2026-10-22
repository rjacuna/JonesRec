import JonesRec.SkeinUV.SegmentDistance
import JonesRec.SkeinUV.ProjectionShear
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Separation.Hausdorff

/-! The complete finite polygon collision argument. Pair certificates contain
only exact quadratic optimality or box inequalities; corner certificates are
the runtime's length and dot/cross tests, never an assumed isotopy. -/
namespace JonesRec.SkeinUV.PolygonMotion
noncomputable section
open PolygonPerturbation SegmentDistance
open scoped RealInnerProductSpace

inductive PairClear (a b c d : Space) (B : ℝ) : Prop where
  | box (h : 4*B^2<boxLower a b c d)
  | closest (s t : ℝ)
      (hs : Optimal s ⟪b-a,residual (a-c) (b-a) (d-c) s t⟫)
      (ht : Optimal t (-⟪d-c,residual (a-c) (b-a) (d-c) s t⟫))
      (h : 4*B^2<‖residual (a-c) (b-a) (d-c) s t‖^2)

theorem PairClear.disjoint {a b c d : Space} {B : ℝ} (h : PairClear a b c d B)
    (a' b' c' d' : Space) (time s t : ℝ)
    (ha : dist a' a≤B) (hb : dist b' b≤B) (hc : dist c' c≤B) (hd : dist d' d≤B)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1) :
    blend s (blend time a a') (blend time b b')≠blend t (blend time c c') (blend time d d') := by
  cases h with
  | box h => exact box_pair_disjoint a b c d a' b' c' d' B time s t ha hb hc hd h htime hs ht
  | closest s0 t0 hgs hgt h =>
    exact certified_pair_disjoint a b c d a' b' c' d' s0 t0 B time s t ha hb hc hd hgs hgt h htime hs ht

structure Data (n : ℕ) where
  next : Equiv.Perm (Fin n)
  original : Fin n → Space
  perturbed : Fin n → Space
  bound : ℝ

namespace Data
variable {n : ℕ}

def vertex (d : Data n) (time : ℝ) (i : Fin n) := blend time (d.original i) (d.perturbed i)
def point (d : Data n) (time : ℝ) (i : Fin n) (s : ℝ) := blend s (d.vertex time i) (d.vertex time (d.next i))

def CornerGuard (d : Data n) (i : Fin n) : Prop :=
  let u := d.original i-d.original (d.next i)
  let v := d.original (d.next (d.next i))-d.original (d.next i)
  ⟪u,v⟫ < -(4*d.bound*(l1 u+l1 v)+16*d.bound^2) ∨
    (4*d.bound*(l1 u+l1 v)+16*d.bound^2)^2 < ‖cross u v‖^2

structure Checked (d : Data n) : Prop where
  displacement : ∀ i, dist (d.perturbed i) (d.original i)≤d.bound
  length : ∀ i, 16*d.bound^2<‖d.original i-d.original (d.next i)‖^2
  corner : ∀ i, d.CornerGuard i
  nonadjacent : ∀ i j, i≠j → d.next i≠j → d.next j≠i →
    PairClear (d.original i) (d.original (d.next i)) (d.original j) (d.original (d.next j)) d.bound

/-- Only equal edge parameters or the prescribed shared endpoints are the
same polygon point. This is independent of all coordinates and motion times. -/
def SamePoint (d : Data n) (i j : Fin n) (s t : ℝ) : Prop :=
  (i=j ∧ s=t) ∨ (d.next i=j ∧ s=1 ∧ t=0) ∨ (d.next j=i ∧ s=0 ∧ t=1)

theorem blend_injective (a b : Space) (hba : b≠a) {s t : ℝ}
    (he : blend s a b=blend t a b) : s=t := by
  have hz : (s-t) • (b-a)=0 := by
    calc
      _ = blend s a b-blend t a b := by simp only [blend,sub_smul,smul_sub,one_smul]; abel
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hba))

theorem edge_ne (d : Data n) (h : d.Checked) (time : ℝ) (htime : time∈Set.Icc (0:ℝ) 1) (i : Fin n) :
    d.vertex time i≠d.vertex time (d.next i) := by
  have hm := moving_vector_bound (d.original i) (d.original (d.next i))
    (d.perturbed i) (d.perturbed (d.next i)) d.bound time (h.displacement i) (h.displacement (d.next i)) htime
  have hB : 0≤d.bound := (dist_nonneg).trans (h.displacement i)
  let du := (d.vertex time i-d.vertex time (d.next i))-(d.original i-d.original (d.next i))
  have hdu : ‖du‖≤4*d.bound := hm.trans (by linarith)
  have hn := perturbed_vector_ne_zero (d.original i-d.original (d.next i)) du (4*d.bound) hdu (by nlinarith [h.length i])
  have he : (d.original i-d.original (d.next i))+du=d.vertex time i-d.vertex time (d.next i) := by dsimp [du]; abel
  rw [he] at hn
  exact sub_ne_zero.mp hn

theorem adjacent_only_endpoint (d : Data n) (h : d.Checked) (time s t : ℝ)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1)
    (i : Fin n) (he : d.point time i s=d.point time (d.next i) t) : s=1 ∧ t=0 := by
  have her : (1-s) • (d.vertex time i-d.vertex time (d.next i))=
      t • (d.vertex time (d.next (d.next i))-d.vertex time (d.next i)) := by
    calc
      _ = d.point time i s-d.vertex time (d.next i) := by simp only [point,blend,smul_sub,sub_smul,one_smul]; abel
      _ = d.point time (d.next i) t-d.vertex time (d.next i) := congrArg (fun x => x-d.vertex time (d.next i)) he
      _ = _ := by simp only [point,blend,smul_sub,sub_smul,one_smul]; abel
  have hlen : 16*d.bound^2<‖d.original (d.next (d.next i))-d.original (d.next i)‖^2 := by
    simpa only [norm_sub_rev] using h.length (d.next i)
  have hr := runtime_corner_safe (d.original i) (d.original (d.next i))
    (d.original (d.next (d.next i))) (d.perturbed i) (d.perturbed (d.next i))
    (d.perturbed (d.next (d.next i))) d.bound time (1-s) t
    (h.displacement i) (h.displacement (d.next i)) (h.displacement (d.next (d.next i)))
    htime (h.length i) hlen (h.corner i) (by linarith [hs.2]) ht.1 her
  exact ⟨by linarith [hr.1],hr.2⟩

/-- Every time-slice has exactly the original combinatorial endpoint
identifications. All nonadjacent and adjacent cases are discharged. -/
theorem point_eq_iff (d : Data n) (h : d.Checked) (time s t : ℝ)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1)
    (i j : Fin n) : d.point time i s=d.point time j t ↔ d.SamePoint i j s t := by
  constructor
  · intro he
    by_cases hij : i=j
    · subst j
      exact Or.inl ⟨rfl,blend_injective _ _ (Ne.symm (d.edge_ne h time htime i)) he⟩
    · by_cases hn : d.next i=j
      · subst j
        exact Or.inr (Or.inl ⟨rfl,d.adjacent_only_endpoint h time s t htime hs ht i he⟩)
      · by_cases hj : d.next j=i
        · subst i
          have hh := d.adjacent_only_endpoint h time t s htime ht hs j he.symm
          exact Or.inr (Or.inr ⟨rfl,hh.2,hh.1⟩)
        · exact ((h.nonadjacent i j hij hn hj).disjoint
            (d.perturbed i) (d.perturbed (d.next i)) (d.perturbed j) (d.perturbed (d.next j))
            time s t (h.displacement i) (h.displacement (d.next i))
            (h.displacement j) (h.displacement (d.next j)) htime hs ht he).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp [point]

theorem original_eq_iff (d : Data n) (h : d.Checked) (time s t : ℝ)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1)
    (i j : Fin n) : d.point time i s=d.point time j t ↔ d.point 0 i s=d.point 0 j t := by
  rw [d.point_eq_iff h time s t htime hs ht i j,d.point_eq_iff h 0 s t (by constructor <;> norm_num) hs ht i j]

abbrev Parameters (n : ℕ) := Fin n × Set.Icc (0:ℝ) 1

def parametrize (d : Data n) (time : ℝ) (p : Parameters n) : Space := d.point time p.1 p.2

def sourceSetoid (d : Data n) : Setoid (Parameters n) := Setoid.ker (d.parametrize 0)

/-- The actual compact polygon point-set, with its endpoint identifications. -/
abbrev Domain (d : Data n) := Quotient d.sourceSetoid

theorem respects_source (d : Data n) (h : d.Checked) (time : Set.Icc (0:ℝ) 1)
    (p q : Parameters n) (he : d.sourceSetoid p q) :
    d.parametrize time p=d.parametrize time q :=
  (d.original_eq_iff h time p.2 q.2 time.property p.2.property q.2.property p.1 q.1).2 he

/-- The simultaneous vertex motion descends to the original polygon. -/
def motion (d : Data n) (h : d.Checked) (time : Set.Icc (0:ℝ) 1) : d.Domain → Space :=
  Quotient.lift (d.parametrize time) (d.respects_source h time)

theorem motion_injective (d : Data n) (h : d.Checked) (time : Set.Icc (0:ℝ) 1) :
    Function.Injective (d.motion h time) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b he
  apply Quotient.sound
  exact (d.original_eq_iff h time a.2 b.2 time.property a.2.property b.2.property a.1 b.1).1 he

theorem parametrize_continuous (d : Data n) :
    Continuous (fun p : ℝ × Parameters n => d.parametrize p.1 p.2) := by
  have h0 : Continuous d.original := continuous_of_discreteTopology
  have h1 : Continuous d.perturbed := continuous_of_discreteTopology
  have hn : Continuous d.next := continuous_of_discreteTopology
  unfold parametrize point vertex blend
  fun_prop

theorem motion_continuous (d : Data n) (h : d.Checked) (time : Set.Icc (0:ℝ) 1) :
    Continuous (d.motion h time) :=
  ((d.parametrize_continuous).comp (continuous_const.prodMk continuous_id)).quotient_lift _

/-- Each intermediate polygon is a topological embedding of the original
compact polygon domain, not merely a list of nonzero edge vectors. -/
theorem motion_isEmbedding (d : Data n) (h : d.Checked) (time : Set.Icc (0:ℝ) 1) :
    Topology.IsEmbedding (d.motion h time) :=
  ((d.motion_continuous h time).isClosedEmbedding (d.motion_injective h time)).isEmbedding

/-- Joint continuity makes this a genuine isotopy of embeddings. -/
theorem motion_joint_continuous (d : Data n) (h : d.Checked) :
    Continuous (fun p : Set.Icc (0:ℝ) 1 × d.Domain => d.motion h p.1 p.2) := by
  apply (isQuotientMap_quotient_mk' (s:=d.sourceSetoid)).continuous_lift_prod_right
  exact (d.parametrize_continuous).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Combine the physical per-vertex motion with the chosen coordinate shear.
Both operations start at the identity, and the final map has the compiler's
perturbed, sheared coordinates. -/
def projectedMotion (d : Data n) (h : d.Checked) (horizontal height heightY : ℝ)
    (time : Set.Icc (0:ℝ) 1) (p : d.Domain) : Space :=
  ProjectionShear.euclideanIsotopy horizontal height heightY time (d.motion h time p)

theorem projectedMotion_isEmbedding (d : Data n) (h : d.Checked) (horizontal height heightY : ℝ)
    (time : Set.Icc (0:ℝ) 1) :
    Topology.IsEmbedding (d.projectedMotion h horizontal height heightY time) :=
  (ProjectionShear.euclideanIsotopy horizontal height heightY time).isEmbedding.comp
    (d.motion_isEmbedding h time)

set_option maxHeartbeats 1000000 in
theorem projectedMotion_continuous (d : Data n) (h : d.Checked) (horizontal height heightY : ℝ) :
    Continuous (fun p : Set.Icc (0:ℝ) 1 × d.Domain =>
      d.projectedMotion h horizontal height heightY p.1 p.2) :=
  (ProjectionShear.euclideanIsotopy_continuous horizontal height heightY).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (d.motion_joint_continuous h))

end Data
end
end JonesRec.SkeinUV.PolygonMotion
#print axioms JonesRec.SkeinUV.PolygonMotion.Data.point_eq_iff
#print axioms JonesRec.SkeinUV.PolygonMotion.Data.original_eq_iff

#print axioms JonesRec.SkeinUV.PolygonMotion.Data.motion_isEmbedding
#print axioms JonesRec.SkeinUV.PolygonMotion.Data.motion_joint_continuous

#print axioms JonesRec.SkeinUV.PolygonMotion.Data.projectedMotion_isEmbedding
#print axioms JonesRec.SkeinUV.PolygonMotion.Data.projectedMotion_continuous
