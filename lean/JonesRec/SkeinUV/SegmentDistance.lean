import JonesRec.SkeinUV.PolygonPerturbation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Soundness of the exact closest-point optimality test used by certified_d2.
The certificate is two parameters and the signs of the two derivatives.
Convexity follows from a squared norm, without an assumed minimizer theorem. -/
namespace JonesRec.SkeinUV.SegmentDistance
noncomputable section
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def residual (w u v : V) (s t : ℝ) := w+s • u-t • v

def Optimal (x g : ℝ) : Prop := g=0 ∨ (x=0 ∧ 0≤g) ∨ (x=1 ∧ g≤0)

theorem optimal_product (x g y : ℝ) (h : Optimal x g) (hy : 0≤y ∧ y≤1) :
    0≤(y-x)*g := by
  rcases h with rfl|⟨rfl,hg⟩|⟨rfl,hg⟩
  · simp
  · exact mul_nonneg (by simpa using hy.1) hg
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hy.2]) hg

theorem norm_difference (w u v : V) (s t s0 t0 : ℝ) :
    ‖residual w u v s t‖^2 = ‖residual w u v s0 t0‖^2 +
      ‖(s-s0) • u-(t-t0) • v‖^2 +
      2*((s-s0)*⟪u,residual w u v s0 t0⟫+(t-t0)*(-⟪v,residual w u v s0 t0⟫)) := by
  simp only [← real_inner_self_eq_norm_sq,residual,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm v u,real_inner_comm w u,real_inner_comm w v]
  ring

/-- Successful exact optimality checks certify the minimum over the whole
unit square of segment parameters, not merely the finitely many candidates. -/
theorem minimum_of_optimal (w u v : V) (s0 t0 : ℝ)
    (hs : Optimal s0 ⟪u,residual w u v s0 t0⟫)
    (ht : Optimal t0 (-⟪v,residual w u v s0 t0⟫)) :
    ∀ s∈Set.Icc (0:ℝ) 1, ∀ t∈Set.Icc (0:ℝ) 1,
      ‖residual w u v s0 t0‖^2≤‖residual w u v s t‖^2 := by
  intro s hs' t ht'
  rw [norm_difference w u v s t s0 t0]
  have h1 := optimal_product s0 _ s hs hs'
  have h2 := optimal_product t0 _ t ht ht'
  nlinarith [sq_nonneg ‖(s-s0) • u-(t-t0) • v‖]

/-- The checked squared distance yields a uniform strict separation margin. -/
theorem separation_of_optimal (w u v : V) (s0 t0 B : ℝ) (hB : 0≤B)
    (hs : Optimal s0 ⟪u,residual w u v s0 t0⟫)
    (ht : Optimal t0 (-⟪v,residual w u v s0 t0⟫))
    (hd : 4*B^2<‖residual w u v s0 t0‖^2) :
    ∀ s∈Set.Icc (0:ℝ) 1, ∀ t∈Set.Icc (0:ℝ) 1,
      2*B<‖residual w u v s t‖ := by
  intro s hs' t ht'
  have hmin := minimum_of_optimal w u v s0 t0 hs ht s hs' t ht'
  nlinarith [norm_nonneg (residual w u v s t)]

open PolygonPerturbation

theorem segment_residual (a b c d : V) (s t : ℝ) :
    blend s a b-blend t c d=residual (a-c) (b-a) (d-c) s t := by
  simp only [blend,residual,smul_sub,sub_smul,one_smul]
  abel

/-- Both actual minimizer gradients are checked arithmetically by
`certified_d2`; after that check, all moving edge points stay disjoint. -/
theorem certified_pair_disjoint (a b c d a' b' c' d' : V) (s0 t0 B time s t : ℝ)
    (ha : dist a' a≤B) (hb : dist b' b≤B) (hc : dist c' c≤B) (hd : dist d' d≤B)
    (hgs : Optimal s0 ⟪b-a,residual (a-c) (b-a) (d-c) s0 t0⟫)
    (hgt : Optimal t0 (-⟪d-c,residual (a-c) (b-a) (d-c) s0 t0⟫))
    (hsep : 4*B^2<‖residual (a-c) (b-a) (d-c) s0 t0‖^2)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1) :
    blend s (blend time a a') (blend time b b')≠
      blend t (blend time c c') (blend time d d') := by
  apply moving_edges_disjoint a b c d a' b' c' d' B time s t ha hb hc hd htime hs ht
  rw [dist_eq_norm,segment_residual]
  exact separation_of_optimal _ _ _ s0 t0 B ((dist_nonneg).trans ha) hgs hgt hsep s hs t ht

def boxGap (a b c d : ℝ) := max 0 (max (min a b-max c d) (min c d-max a b))

theorem convex_scalar_between (a b t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    min a b≤(1-t)*a+t*b ∧ (1-t)*a+t*b≤max a b := by
  have hm1 := min_le_left a b
  have hm2 := min_le_right a b
  have hM1 := le_max_left a b
  have hM2 := le_max_right a b
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hm1),
      mul_nonneg ht.1 (sub_nonneg.mpr hm2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hM1),
      mul_nonneg ht.1 (sub_nonneg.mpr hM2)]

theorem boxGap_le_abs (a b c d x y : ℝ)
    (hx : min a b≤x ∧ x≤max a b) (hy : min c d≤y ∧ y≤max c d) :
    boxGap a b c d≤|x-y| := by
  apply max_le (abs_nonneg _)
  apply max_le
  · have h := le_abs_self (x-y)
    linarith [hx.1,hy.2]
  · have h := neg_le_abs (x-y)
    linarith [hy.1,hx.2]

def boxLower (a b c d : Space) : ℝ := ∑ i, (boxGap (a i) (b i) (c i) (d i))^2

/-- The axis-aligned box shortcut in certify_perturbation is a lower bound
for every pair of points on the full segments. -/
theorem boxLower_le_distance (a b c d : Space) (s t : ℝ)
    (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1) :
    boxLower a b c d≤‖blend s a b-blend t c d‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  have h := boxGap_le_abs (a i) (b i) (c i) (d i)
    ((1-s)*a i+s*b i) ((1-t)*c i+t*d i)
    (convex_scalar_between _ _ _ hs) (convex_scalar_between _ _ _ ht)
  have h0 : 0≤boxGap (a i) (b i) (c i) (d i) := le_max_left _ _
  have he := sq_abs (((1-s)*a i+s*b i)-((1-t)*c i+t*d i))
  change (boxGap (a i) (b i) (c i) (d i))^2≤(((1-s)*a i+s*b i)-((1-t)*c i+t*d i))^2
  nlinarith [abs_nonneg (((1-s)*a i+s*b i)-((1-t)*c i+t*d i))]

/-- Soundness of the branch that skips the closest-point calculation. -/
theorem box_pair_disjoint (a b c d a' b' c' d' : Space) (B time s t : ℝ)
    (ha : dist a' a≤B) (hb : dist b' b≤B) (hc : dist c' c≤B) (hd : dist d' d≤B)
    (hsep : 4*B^2<boxLower a b c d)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (ht : t∈Set.Icc (0:ℝ) 1) :
    blend s (blend time a a') (blend time b b')≠
      blend t (blend time c c') (blend time d d') := by
  apply moving_edges_disjoint a b c d a' b' c' d' B time s t ha hb hc hd htime hs ht
  have hl := boxLower_le_distance a b c d s t hs ht
  have hB : 0≤B := (dist_nonneg).trans ha
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (blend s a b-blend t c d)]

def verticalPoint (x z : ℝ) : Space := WithLp.toLp 2 ![x,1,z]

/-- Dynamic obstacle endpoints cover every point of the puncture line in
the complete height range used by the simultaneous vertex motion. -/
theorem vertical_segment_covers (x lo hi : ℝ) (hlohi : lo<hi) (p : Space)
    (hx : p 0=x) (hy : p 1=1) (hz : lo≤p 2 ∧ p 2≤hi) :
    ∃ t∈Set.Icc (0:ℝ) 1, p=blend t (verticalPoint x lo) (verticalPoint x hi) := by
  let t := (p 2-lo)/(hi-lo)
  have hden : 0<hi-lo := sub_pos.mpr hlohi
  have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hz.1) hden.le
  have ht1 : t≤1 := (div_le_one hden).2 (by linarith [hz.2])
  refine ⟨t,⟨ht0,ht1⟩,?_⟩
  have he : t*(hi-lo)=p 2-lo := div_mul_cancel₀ _ hden.ne'
  ext i
  fin_cases i
  · simp [blend,verticalPoint,hx]
    ring
  · simp [blend,verticalPoint,hy]
  · change p 2=(1-t)*lo+t*hi
    nlinarith [he]

/-- A checked finite obstacle segment excludes the entire puncture line
wherever the polygon's swept height range is contained in that segment. -/
theorem certified_puncture_avoided (a b a' b' : Space) (x lo hi B s0 t0 time s : ℝ)
    (hlohi : lo<hi) (hB : 0≤B) (ha : dist a' a≤B) (hb : dist b' b≤B)
    (hgs : Optimal s0 ⟪b-a,residual (a-verticalPoint x lo) (b-a)
      (verticalPoint x hi-verticalPoint x lo) s0 t0⟫)
    (hgt : Optimal t0 (-⟪verticalPoint x hi-verticalPoint x lo,
      residual (a-verticalPoint x lo) (b-a) (verticalPoint x hi-verticalPoint x lo) s0 t0⟫))
    (hd : 4*B^2<‖residual (a-verticalPoint x lo) (b-a)
      (verticalPoint x hi-verticalPoint x lo) s0 t0‖^2)
    (htime : time∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1)
    (hz : lo≤(blend s (blend time a a') (blend time b b')) 2 ∧
      (blend s (blend time a a') (blend time b b')) 2≤hi) :
    ¬((blend s (blend time a a') (blend time b b')) 0=x ∧
      (blend s (blend time a a') (blend time b b')) 1=1) := by
  rintro ⟨hx,hy⟩
  obtain ⟨t,ht,he⟩ := vertical_segment_covers x lo hi hlohi _ hx hy hz
  have h := certified_pair_disjoint a b (verticalPoint x lo) (verticalPoint x hi)
    a' b' (verticalPoint x lo) (verticalPoint x hi) s0 t0 B time s t ha hb
    (by simpa using hB) (by simpa using hB) hgs hgt hd htime hs ht
  exact h (by simpa using he)

end
end JonesRec.SkeinUV.SegmentDistance
#print axioms JonesRec.SkeinUV.SegmentDistance.minimum_of_optimal
#print axioms JonesRec.SkeinUV.SegmentDistance.separation_of_optimal

#print axioms JonesRec.SkeinUV.SegmentDistance.certified_pair_disjoint
#print axioms JonesRec.SkeinUV.SegmentDistance.box_pair_disjoint

#print axioms JonesRec.SkeinUV.SegmentDistance.certified_puncture_avoided
