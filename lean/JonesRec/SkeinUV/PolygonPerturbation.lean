import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

/-! Quantitative geometric bounds used by `certify_perturbation`.
The interpolation is the simultaneous straight-line motion of all vertices.
-/
namespace JonesRec.SkeinUV.PolygonPerturbation
noncomputable section
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def blend (t : ℝ) (a b : V) : V := (1-t) • a+t • b

@[simp] theorem blend_zero (a b : V) : blend 0 a b=a := by simp [blend]
@[simp] theorem blend_self (t : ℝ) (a : V) : blend t a a=a := by
  simp only [blend,← add_smul]
  simp

@[simp] theorem blend_one (a b : V) : blend 1 a b=b := by simp [blend]

theorem blend_sub (t : ℝ) (a b c d : V) :
    blend t a b-blend t c d=blend t (a-c) (b-d) := by
  simp only [blend,smul_sub]
  abel

theorem norm_blend_le (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (a b : V) :
    ‖blend t a b‖≤(1-t)*‖a‖+t*‖b‖ := by
  calc
    _ ≤ ‖(1-t) • a‖+‖t • b‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.2]),abs_of_nonneg ht.1]

theorem dist_blend_le (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1)
    (a b c d : V) (B : ℝ) (ha : dist a c≤B) (hb : dist b d≤B) :
    dist (blend t a b) (blend t c d)≤B := by
  rw [dist_eq_norm,blend_sub]
  have h := norm_blend_le t ht (a-c) (b-d)
  rw [dist_eq_norm] at ha hb
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
    mul_nonneg ht.1 (sub_nonneg.mpr hb)]

/-- Every point of an edge stays within the vertex displacement bound,
uniformly throughout the simultaneous vertex motion. -/
theorem moving_edge_bound (a b a' b' : V) (B t s : ℝ)
    (ha : dist a' a≤B) (hb : dist b' b≤B)
    (ht : t∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) :
    dist (blend s (blend t a a') (blend t b b')) (blend s a b)≤B := by
  have hB : 0≤B := (dist_nonneg).trans ha
  have h1 := dist_blend_le t ht a a' a a B (by simpa using hB) ha
  have h2 := dist_blend_le t ht b b' b b B (by simpa using hB) hb
  exact dist_blend_le s hs (blend t a a') (blend t b b') a b B (by simpa using h1) (by simpa using h2)

/-- The source's strict 2B separation criterion prevents collision of any
points on two moving nonadjacent edges, at every interpolation time. -/
theorem moving_edges_disjoint (a b c d a' b' c' d' : V) (B t s u : ℝ)
    (ha : dist a' a≤B) (hb : dist b' b≤B) (hc : dist c' c≤B) (hd : dist d' d≤B)
    (ht : t∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1)
    (hsep : 2*B<dist (blend s a b) (blend u c d)) :
    blend s (blend t a a') (blend t b b')≠blend u (blend t c c') (blend t d d') := by
  intro he
  have h1 := moving_edge_bound a b a' b' B t s ha hb ht hs
  have h2 := moving_edge_bound c d c' d' B t u hc hd ht hu
  rw [← he] at h2
  have htri := dist_triangle (blend s a b) (blend s (blend t a a') (blend t b b')) (blend u c d)
  have h1r : dist (blend s a b) (blend s (blend t a a') (blend t b b'))≤B := by
    simpa only [dist_comm] using h1
  linarith

abbrev Space := EuclideanSpace ℝ (Fin 3)

def l1 (u : Space) : ℝ := |u 0|+|u 1|+|u 2|

theorem norm_le_l1 (u : Space) : ‖u‖≤l1 u := by
  have hnorm := EuclideanSpace.real_norm_sq_eq u
  simp only [Fin.sum_univ_three] at hnorm
  have h0 := abs_nonneg (u 0)
  have h1 := abs_nonneg (u 1)
  have h2 := abs_nonneg (u 2)
  have h01 := mul_nonneg h0 h1
  have h02 := mul_nonneg h0 h2
  have h12 := mul_nonneg h1 h2
  have he0 := sq_abs (u 0)
  have he1 := sq_abs (u 1)
  have he2 := sq_abs (u 2)
  dsimp [l1]
  nlinarith [norm_nonneg u]

def cross (u v : Space) : Space := WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

theorem norm_cross_le (u v : Space) : ‖cross u v‖≤‖u‖*‖v‖ := by
  rw [cross,InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sin_le_one _)

theorem cross_change (u v du dv : Space) :
    cross (u+du) (v+dv)-cross u v=cross du v+cross u dv+cross du dv := by
  ext i
  fin_cases i <;> simp [cross,cross_apply] <;> ring

theorem norm_cross_change_le (u v du dv : Space) (D : ℝ)
    (hdu : ‖du‖≤D) (hdv : ‖dv‖≤D) :
    ‖cross (u+du) (v+dv)-cross u v‖≤D*(l1 u+l1 v)+D^2 := by
  have hD : 0≤D := (norm_nonneg du).trans hdu
  calc
    _ = ‖cross du v+cross u dv+cross du dv‖ := by rw [cross_change]
    _ ≤ ‖cross du v‖+‖cross u dv‖+‖cross du dv‖ := norm_add₃_le
    _ ≤ ‖du‖*‖v‖+‖u‖*‖dv‖+‖du‖*‖dv‖ := add_le_add (add_le_add (norm_cross_le _ _) (norm_cross_le _ _)) (norm_cross_le _ _)
    _ ≤ D*‖v‖+‖u‖*D+D*D := by gcongr
    _ ≤ D*l1 v+l1 u*D+D*D := by gcongr <;> apply norm_le_l1
    _ = _ := by ring

theorem inner_change_le (u v du dv : Space) (D : ℝ)
    (hdu : ‖du‖≤D) (hdv : ‖dv‖≤D) :
    ⟪u+du,v+dv⟫≤⟪u,v⟫+D*(l1 u+l1 v)+D^2 := by
  have hD : 0≤D := (norm_nonneg du).trans hdu
  have he : ⟪u+du,v+dv⟫=⟪u,v⟫+⟪du,v⟫+⟪u,dv⟫+⟪du,dv⟫ := by
    simp only [inner_add_left,inner_add_right]
    ring
  calc
    _ = _ := he
    _ ≤ ⟪u,v⟫+‖du‖*‖v‖+‖u‖*‖dv‖+‖du‖*‖dv‖ := by
      gcongr <;> apply real_inner_le_norm
    _ ≤ ⟪u,v⟫+D*‖v‖+‖u‖*D+D*D := by gcongr
    _ ≤ ⟪u,v⟫+D*l1 v+l1 u*D+D*D := by gcongr <;> apply norm_le_l1
    _ = _ := by ring

/-- The two alternatives in the runtime's adjacent-edge guard remain valid
after every vertex displacement: negative dot product, or nonzero cross product. -/
theorem adjacent_guard_stable (u v du dv : Space) (D : ℝ)
    (hdu : ‖du‖≤D) (hdv : ‖dv‖≤D)
    (guard : ⟪u,v⟫ < -(D*(l1 u+l1 v)+D^2) ∨
      (D*(l1 u+l1 v)+D^2)^2 < ‖cross u v‖^2) :
    ⟪u+du,v+dv⟫<0 ∨ cross (u+du) (v+dv)≠0 := by
  rcases guard with hneg|hcross
  · exact Or.inl (by linarith [inner_change_le u v du dv D hdu hdv])
  · right
    intro he
    have hb := norm_cross_change_le u v du dv D hdu hdv
    rw [he,zero_sub,norm_neg] at hb
    have hD : 0≤D := (norm_nonneg du).trans hdu
    have hu : 0≤l1 u := (norm_nonneg u).trans (norm_le_l1 u)
    have hv : 0≤l1 v := (norm_nonneg v).trans (norm_le_l1 v)
    have hR : 0≤D*(l1 u+l1 v)+D^2 := by positivity
    nlinarith [norm_nonneg (cross u v)]

@[simp] theorem cross_self_eq_zero (u : Space) : cross u u=0 := by
  ext i
  fin_cases i <;> simp [cross,cross_apply]

@[simp] theorem cross_smul_left (s : ℝ) (u v : Space) : cross (s • u) v=s • cross u v := by
  ext i
  fin_cases i <;> simp [cross,cross_apply] <;> ring

/-- Either surviving guard excludes overlap of the positive rays. -/
theorem rays_meet_only_at_origin (u v : Space) (hu : u≠0) (hv : v≠0)
    (guard : ⟪u,v⟫<0 ∨ cross u v≠0) (s t : ℝ) (hs : 0≤s) (ht : 0≤t)
    (he : s • u=t • v) : s=0 ∧ t=0 := by
  by_cases hz : s=0
  · subst s
    simp only [zero_smul] at he
    have h := smul_eq_zero.mp he.symm
    exact ⟨rfl,h.resolve_right hv⟩
  · have hsp : 0<s := lt_of_le_of_ne hs (Ne.symm hz)
    rcases guard with hdot|hcross
    · have hi := congrArg (fun x : Space => ⟪x,v⟫) he
      simp only [real_inner_smul_left,real_inner_self_eq_norm_sq] at hi
      have hneg := mul_neg_of_pos_of_neg hsp hdot
      have hpos := mul_nonneg ht (sq_nonneg ‖v‖)
      linarith
    · have hc := congrArg (fun x : Space => cross x v) he
      simp only [cross_smul_left,cross_self_eq_zero,smul_zero] at hc
      exact (hcross ((smul_eq_zero.mp hc).resolve_left hz)).elim

/-- The source's squared edge-length guard rules out a collapsed edge. -/
theorem perturbed_vector_ne_zero (u du : Space) (D : ℝ)
    (hd : ‖du‖≤D) (hu : D^2<‖u‖^2) : u+du≠0 := by
  intro he
  have hn : ‖u‖=‖du‖ := by
    have h : u = -du := eq_neg_of_add_eq_zero_left he
    rw [h,norm_neg]
  have hD : 0≤D := (norm_nonneg du).trans hd
  nlinarith [norm_nonneg u]

/-- Direct consequence of all three adjacent-edge tests made by the runtime. -/
theorem adjacent_edges_safe (u v du dv : Space) (D : ℝ)
    (hdu : ‖du‖≤D) (hdv : ‖dv‖≤D)
    (hu : D^2<‖u‖^2) (hv : D^2<‖v‖^2)
    (guard : ⟪u,v⟫ < -(D*(l1 u+l1 v)+D^2) ∨
      (D*(l1 u+l1 v)+D^2)^2 < ‖cross u v‖^2)
    (s t : ℝ) (hs : 0≤s) (ht : 0≤t)
    (he : s • (u+du)=t • (v+dv)) : s=0 ∧ t=0 :=
  rays_meet_only_at_origin _ _ (perturbed_vector_ne_zero u du D hdu hu)
    (perturbed_vector_ne_zero v dv D hdv hv)
    (adjacent_guard_stable u v du dv D hdu hdv guard) s t hs ht he

/-- The displacement of an edge vector is at most twice the vertex bound. -/
theorem moving_vector_bound (a p a' p' : Space) (B t : ℝ)
    (ha : dist a' a≤B) (hp : dist p' p≤B) (ht : t∈Set.Icc (0:ℝ) 1) :
    ‖(blend t a a'-blend t p p')-(a-p)‖≤2*B := by
  have hB : 0≤B := (dist_nonneg).trans ha
  have h1 : dist (blend t a a') a≤B := by
    simpa using dist_blend_le t ht a a' a a B (by simpa using hB) ha
  have h2 : dist (blend t p p') p≤B := by
    simpa using dist_blend_le t ht p p' p p B (by simpa using hB) hp
  rw [dist_eq_norm] at h1 h2
  have he : (blend t a a'-blend t p p')-(a-p)=(blend t a a'-a)-(blend t p p'-p) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Runtime constants, without shrinking its admitted perturbations. Every
adjacent pair meets only at its common moving vertex, at every time. -/
theorem runtime_corner_safe (a p b a' p' b' : Space) (B time s t : ℝ)
    (ha : dist a' a≤B) (hp : dist p' p≤B) (hb : dist b' b≤B)
    (htime : time∈Set.Icc (0:ℝ) 1)
    (hleft : 16*B^2<‖a-p‖^2) (hright : 16*B^2<‖b-p‖^2)
    (guard : ⟪a-p,b-p⟫ < -(4*B*(l1 (a-p)+l1 (b-p))+16*B^2) ∨
      (4*B*(l1 (a-p)+l1 (b-p))+16*B^2)^2 < ‖cross (a-p) (b-p)‖^2)
    (hs : 0≤s) (ht : 0≤t)
    (he : s • (blend time a a'-blend time p p')=
      t • (blend time b b'-blend time p p')) : s=0 ∧ t=0 := by
  have hB : 0≤B := (dist_nonneg).trans ha
  let du := (blend time a a'-blend time p p')-(a-p)
  let dv := (blend time b b'-blend time p p')-(b-p)
  have hu : ‖du‖≤4*B := (moving_vector_bound a p a' p' B time ha hp htime).trans (by linarith)
  have hv : ‖dv‖≤4*B := (moving_vector_bound b p b' p' B time hb hp htime).trans (by linarith)
  have hude : (a-p)+du=blend time a a'-blend time p p' := by dsimp [du]; abel
  have hvde : (b-p)+dv=blend time b b'-blend time p p' := by dsimp [dv]; abel
  apply adjacent_edges_safe (a-p) (b-p) du dv (4*B) hu hv
    (by nlinarith [hleft]) (by nlinarith [hright])
  · convert guard using 1 <;> ring
  · exact hs
  · exact ht
  · simpa only [hude,hvde] using he

end
end JonesRec.SkeinUV.PolygonPerturbation
#print axioms JonesRec.SkeinUV.PolygonPerturbation.moving_edges_disjoint
#print axioms JonesRec.SkeinUV.PolygonPerturbation.adjacent_guard_stable

#print axioms JonesRec.SkeinUV.PolygonPerturbation.runtime_corner_safe
