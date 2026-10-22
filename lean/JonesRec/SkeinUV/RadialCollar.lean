import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Local algebra and independent-depth separation for a radial collar.
These are ingredients for the runtime certificate, not a completed theorem
identifying its polygon with the knot's preferred peripheral framing. -/
namespace JonesRec.SkeinUV.RadialCollar
noncomputable section

abbrev Space := Fin 3 → ℝ
def blend (t : ℝ) (a b : Space) : Space := (1-t) • a+t • b
def cross (u v : Space) : Space := crossProduct u v

@[simp] theorem cross_self_eq_zero (u : Space) : cross u u=0 := by
  ext i
  fin_cases i <;> simp [cross]

@[simp] theorem cross_smul_left (s : ℝ) (u v : Space) : cross (s • u) v=s • cross u v := by
  ext i
  fin_cases i <;> simp [cross,cross_apply]

theorem rays_meet_only_at_origin (u v : Space) (_hu : u≠0) (hv : v≠0)
    (guard : dotProduct u v<0 ∨ cross u v≠0) (s t : ℝ) (hs : 0≤s) (ht : 0≤t)
    (he : s • u=t • v) : s=0 ∧ t=0 := by
  by_cases hz : s=0
  · subst s
    simp only [zero_smul] at he
    exact ⟨rfl,(smul_eq_zero.mp he.symm).resolve_right hv⟩
  · have hsp : 0<s := lt_of_le_of_ne hs (Ne.symm hz)
    rcases guard with hdot|hcross
    · have hi := congrArg (fun x : Space => dotProduct x v) he
      simp only [smul_dotProduct,smul_eq_mul] at hi
      have hneg := mul_neg_of_pos_of_neg hsp hdot
      have hvv : 0≤dotProduct v v := by
        simp only [dotProduct,Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
      have hpos := mul_nonneg ht hvv
      linarith
    · have hc := congrArg (fun x : Space => cross x v) he
      simp only [cross_smul_left,cross_self_eq_zero,smul_zero] at hc
      exact (hcross ((smul_eq_zero.mp hc).resolve_left hz)).elim

def face (p u r : Space) (s t : ℝ) : Space :=
  p + ((1-t)*s) • u + t • r

theorem face_is_radial (p u r : Space) (s t : ℝ) :
    face p u r s t = blend t (p+s • u) (p+r) := by
  simp only [face,blend,smul_add,smul_smul]
  module

theorem cross_add_left (u v r : Space) : cross (u+v) r=cross u r+cross v r := by
  ext i
  fin_cases i <;> simp [cross,cross_apply]

theorem cross_sub_left (u v r : Space) : cross (u-v) r=cross u r-cross v r := by
  ext i
  fin_cases i <;> simp [cross,cross_apply]

theorem face_cross (p u r : Space) (s t : ℝ) :
    cross (face p u r s t-p) r = ((1-t)*s) • cross u r := by
  have he : face p u r s t-p=((1-t)*s) • u+t • r := by unfold face; abel
  rw [he]
  simp only [cross_add_left,cross_smul_left,
    cross_self_eq_zero,smul_zero,add_zero]

/-- Adjacent faces meet only at the same point of their common radial seam.
The two depths t and t' are independent, unlike a same-time isotopy check. -/
theorem adjacent_faces (p u v r : Space)
    (hu : cross u r≠0) (hv : cross v r≠0)
    (guard : dotProduct (cross u r) (cross v r)<0 ∨ cross (cross u r) (cross v r)≠0)
    (s s' t t' : ℝ) (hs : 0≤s) (hs' : 0≤s') (ht : t<1) (ht' : t'<1)
    (he : face p u r s t=face p v r s' t') :
    s=0 ∧ s'=0 ∧ t=t' := by
  have hc := congrArg (fun x : Space => cross (x-p) r) he
  rw [face_cross,face_cross] at hc
  obtain ⟨h1,h2⟩ := rays_meet_only_at_origin _ _ hu hv guard
    ((1-t)*s) ((1-t')*s') (mul_nonneg (by linarith) hs)
    (mul_nonneg (by linarith) hs') hc
  have hs0 : s=0 := (mul_eq_zero.mp h1).resolve_left (by linarith)
  have hs0' : s'=0 := (mul_eq_zero.mp h2).resolve_left (by linarith)
  have hr : r≠0 := by intro h; simp [h,cross,cross_apply] at hu
  simp only [hs0,hs0',face,mul_zero,zero_smul,add_zero,add_right_inj] at he
  have he' : (t-t') • r=0 := by rw [sub_smul,he,sub_self]
  have htt : t=t' := sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_right hr)
  exact ⟨hs0,hs0',htt⟩

/-- A single radial face has unique edge and depth coordinates. -/
theorem face_injective (p u r : Space) (hu : cross u r≠0)
    (s s' t t' : ℝ) (_ht : t<1) (ht' : t'<1)
    (he : face p u r s t=face p u r s' t') : s=s' ∧ t=t' := by
  have hc := congrArg (fun x : Space => cross (x-p) r) he
  rw [face_cross,face_cross] at hc
  have hz : (((1-t)*s)-((1-t')*s')) • cross u r=0 := by
    rw [sub_smul,hc,sub_self]
  have ha : (1-t)*s=(1-t')*s' :=
    sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hu)
  have hr : r≠0 := by intro h; simp [h,cross,cross_apply] at hu
  have hh : t • r=t' • r := by simpa only [face,ha,add_right_inj] using he
  have hz' : (t-t') • r=0 := by rw [sub_smul,hh,sub_self]
  have htt : t=t' := sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_right hr)
  refine ⟨?_,htt⟩
  rw [htt] at ha
  exact (mul_left_cancel₀ (by linarith : 1-t'≠0)) ha

def l1 (x : Space) : ℝ := |x 0|+|x 1|+|x 2|

theorem l1_nonneg (x : Space) : 0≤l1 x := by
  unfold l1
  positivity

theorem l1_neg (x : Space) : l1 (-x)=l1 x := by simp [l1]

theorem l1_add (x y : Space) : l1 (x+y)≤l1 x+l1 y := by
  unfold l1
  have h0 := abs_add_le (x 0) (y 0)
  have h1 := abs_add_le (x 1) (y 1)
  have h2 := abs_add_le (x 2) (y 2)
  simp only [Pi.add_apply]
  linarith

theorem l1_smul (t : ℝ) (x : Space) : l1 (t • x)=|t| * l1 x := by
  simp only [l1,Pi.smul_apply,smul_eq_mul,abs_mul]
  ring

theorem radius_from_vertices (a b c : Space) (R s : ℝ)
    (ha : l1 (c-a)≤R) (hb : l1 (c-b)≤R) (hs : s∈Set.Icc (0:ℝ) 1) :
    l1 (c-blend s a b)≤R := by
  have hid : c-blend s a b=(1-s) • (c-a)+s • (c-b) := by
    simp only [blend,smul_sub,sub_smul,one_smul]
    module
  rw [hid]
  have h := l1_add ((1-s) • (c-a)) (s • (c-b))
  rw [l1_smul,l1_smul,abs_of_nonneg (by linarith [hs.2]),abs_of_nonneg hs.1] at h
  have h1 := mul_le_mul_of_nonneg_left ha (show 0≤1-s by linarith [hs.2])
  have h2 := mul_le_mul_of_nonneg_left hb hs.1
  nlinarith

theorem dot_self_nonneg (u : Space) : 0≤dotProduct u u := by
  simp only [dotProduct,Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]

theorem cauchy_three (u v : Space) :
    (dotProduct u v)^2≤dotProduct u u*dotProduct v v := by
  have hid : dotProduct u u*dotProduct v v-(dotProduct u v)^2=
      dotProduct (cross u v) (cross u v) := by
    simp [dotProduct,Fin.sum_univ_three,cross,cross_apply]
    ring
  have h := dot_self_nonneg (cross u v)
  linarith

/-- The rational separating-axis shortcut certifies a squared-distance bound. -/
theorem separating_axis_bound (n x : Space) (g B : ℝ)
    (hg : 0≤g) (hn : 0<dotProduct n n)
    (hgap : g≤|dotProduct n x|)
    (hmargin : 4*B^2*dotProduct n n<g^2) :
    4*B^2<dotProduct x x := by
  have hsq : g^2≤(dotProduct n x)^2 := by
    nlinarith [sq_abs (dotProduct n x),abs_nonneg (dotProduct n x)]
  have hc := cauchy_three n x
  by_contra h
  have hle : dotProduct x x≤4*B^2 := le_of_not_gt h
  have hm := mul_le_mul_of_nonneg_left hle hn.le
  nlinarith

def residual (w u v : Space) (s t : ℝ) : Space := w+s • u-t • v
def Optimal (x g : ℝ) : Prop := g=0 ∨ (x=0 ∧ 0≤g) ∨ (x=1 ∧ g≤0)

theorem optimal_product (x g y : ℝ) (h : Optimal x g) (hy : y∈Set.Icc (0:ℝ) 1) :
    0≤(y-x)*g := by
  rcases h with rfl|⟨rfl,hg⟩|⟨rfl,hg⟩
  · simp
  · exact mul_nonneg (by simpa using hy.1) hg
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hy.2]) hg

theorem residual_difference (w u v : Space) (s t s0 t0 : ℝ) :
    dotProduct (residual w u v s t) (residual w u v s t) =
      dotProduct (residual w u v s0 t0) (residual w u v s0 t0) +
      dotProduct ((s-s0) • u-(t-t0) • v) ((s-s0) • u-(t-t0) • v) +
      2*((s-s0)*dotProduct u (residual w u v s0 t0)+
        (t-t0)*(-dotProduct v (residual w u v s0 t0))) := by
  simp only [residual,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm v u,dotProduct_comm w u,dotProduct_comm w v]
  ring

/-- The exact KKT signs checked by both rational and integer implementations
give a lower bound for every real pair of segment parameters. -/
theorem minimum_of_optimal (w u v : Space) (s0 t0 : ℝ)
    (hs : Optimal s0 (dotProduct u (residual w u v s0 t0)))
    (ht : Optimal t0 (-dotProduct v (residual w u v s0 t0)))
    (s t : ℝ) (hs' : s∈Set.Icc (0:ℝ) 1) (ht' : t∈Set.Icc (0:ℝ) 1) :
    dotProduct (residual w u v s0 t0) (residual w u v s0 t0)≤
      dotProduct (residual w u v s t) (residual w u v s t) := by
  rw [residual_difference w u v s t s0 t0]
  have h1 := optimal_product s0 _ s hs hs'
  have h2 := optimal_product t0 _ t ht ht'
  have h3 := dot_self_nonneg ((s-s0) • u-(t-t0) • v)
  nlinarith

/-- For every positive exact separation, a finite number of halvings meets
the strict width criterion. No practical runtime estimate is needed. -/
theorem finite_dyadic_width (initial R D : ℝ)
    (hi : 0 < initial) (hR : 0 < R) (hD : 0 < D) :
    ∃ n : ℕ, 4*((initial*(1/2:ℝ)^n)*R)^2<D := by
  let C := 4*(initial*R)^2
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hD hC)
    (show (1/4:ℝ)<1 by norm_num)
  refine ⟨n,?_⟩
  have hpow : ((1/2:ℝ)^n)^2=(1/4:ℝ)^n := by
    rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
    norm_num
  have heq : 4*((initial*(1/2:ℝ)^n)*R)^2=C*(1/4:ℝ)^n := by
    calc
      _ = C*((1/2:ℝ)^n)^2 := by dsimp [C]; ring
      _ = _ := by rw [hpow]
  rw [heq]
  have h := (lt_div_iff₀ hC).mp hn
  simpa only [mul_comm] using h

theorem square_le_l1 (x : Space) : dotProduct x x≤(l1 x)^2 := by
  simp only [dotProduct,Fin.sum_univ_three,l1]
  have h01 := mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))
  have h02 := mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2))
  have h12 := mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))
  nlinarith [sq_abs (x 0),sq_abs (x 1),sq_abs (x 2)]

theorem squared_separation (x : Space) (B : ℝ) (hB : 0≤B)
    (h : 4*B^2<dotProduct x x) : 2*B<l1 x := by
  nlinarith [square_le_l1 x,l1_nonneg x]

theorem radial_distance (x c : Space) (t : ℝ) :
    l1 (blend t x c-x)=|t| * l1 (c-x) := by
  have he : blend t x c-x=t • (c-x) := by
    simp only [blend,smul_sub,sub_smul,one_smul]
    module
  rw [he,l1_smul]

/-- A separation margin covers two independently chosen points of the strip. -/
theorem independent_depths_disjoint (x y c : Space) (e R t u : ℝ)
    (hR : 0≤R) (hx : l1 (c-x)≤R) (hy : l1 (c-y)≤R)
    (ht : 0≤t ∧ t≤e) (hu : 0≤u ∧ u≤e)
    (hsep : 2*(e*R)<l1 (x-y)) : blend t x c≠blend u y c := by
  intro he
  have h1 : l1 (blend t x c-x)≤e*R := by
    rw [radial_distance,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hx ht.1).trans (mul_le_mul_of_nonneg_right ht.2 hR)
  have h2 : l1 (blend u y c-y)≤e*R := by
    rw [radial_distance,abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left hy hu.1).trans (mul_le_mul_of_nonneg_right hu.2 hR)
  have htri := l1_add (x-blend t x c) (blend u y c-y)
  have hid : (x-blend t x c)+(blend u y c-y)=x-y := by rw [he]; abel
  rw [hid] at htri
  have hn : l1 (x-blend t x c)=l1 (blend t x c-x) := by
    rw [← l1_neg (blend t x c-x)]
    congr 1
    abel
  rw [hn] at htri
  linarith

def Orientation (a b p u : Space) : Prop :=
  (a=p ∧ b=p+u) ∨ (a=p+u ∧ b=p)

theorem oriented_point (a b p u : Space) (h : Orientation a b p u)
    (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
    ∃ r∈Set.Icc (0:ℝ) 1, blend s a b=p+r • u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨s,hs,?_⟩
    simp only [blend,smul_add,sub_smul,one_smul]
    module
  · refine ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
    simp only [blend,smul_add,sub_smul,one_smul]
    module

theorem radial_point (p u c : Space) (s t : ℝ) :
    blend t (p+s • u) c=face p u (c-p) s t := by
  rw [face_is_radial]
  simp

theorem blend_point (a b : Space) (s : ℝ) : blend s a b=a+s • (b-a) := by
  simp only [blend,sub_smul,one_smul,smul_sub]
  module

def Corner (a b d f c : Space) : Prop :=
  ∃ p u v, Orientation a b p u ∧ Orientation d f p v ∧
    cross u (c-p)≠0 ∧ cross v (c-p)≠0 ∧
    (dotProduct (cross u (c-p)) (cross v (c-p))<0 ∨
      cross (cross u (c-p)) (cross v (c-p))≠0)

/-- Assemble the local and separated cases over an arbitrary edge family.
No hypothesis assumes injectivity of the annulus or the desired conclusion.
For a polygon, the second branch is checked only on nonadjacent edge pairs.
The first branch is the finite exact corner test, with either edge orientation.
-/
theorem certified_strip_injective {ι : Type*} (a b : ι → Space) (c : Space) (e R : ℝ)
    (hR : 0≤R) (he : e<1)
    (hn : ∀ i, cross (b i-a i) (c-a i)≠0)
    (hradius : ∀ i s, s∈Set.Icc (0:ℝ) 1 → l1 (c-blend s (a i) (b i))≤R)
    (hpairs : ∀ i j, i≠j → Corner (a i) (b i) (a j) (b j) c ∨
      ∀ s∈Set.Icc (0:ℝ) 1, ∀ r∈Set.Icc (0:ℝ) 1,
        2*(e*R)<l1 (blend s (a i) (b i)-blend r (a j) (b j)))
    (i j : ι) (s r t u : ℝ)
    (hs : s∈Set.Icc (0:ℝ) 1) (hr : r∈Set.Icc (0:ℝ) 1)
    (ht : t∈Set.Icc (0:ℝ) e) (hu : u∈Set.Icc (0:ℝ) e)
    (h : blend t (blend s (a i) (b i)) c=blend u (blend r (a j) (b j)) c) :
    blend s (a i) (b i)=blend r (a j) (b j) ∧ t=u := by
  by_cases hij : i=j
  · subst j
    rw [blend_point (a i) (b i) s,blend_point (a i) (b i) r,
      radial_point,radial_point] at h
    obtain ⟨hsr,htu⟩ := face_injective (a i) (b i-a i) (c-a i) (hn i)
      s r t u (lt_of_le_of_lt ht.2 he) (lt_of_le_of_lt hu.2 he) h
    exact ⟨by rw [hsr],htu⟩
  · rcases hpairs i j hij with hc|hsep
    · obtain ⟨p,v,w,hav,haw,hv,hw,hguard⟩ := hc
      obtain ⟨ss,hss,hsspoint⟩ := oriented_point _ _ _ _ hav s hs
      obtain ⟨rr,hrr,hrrpoint⟩ := oriented_point _ _ _ _ haw r hr
      rw [hsspoint,hrrpoint,radial_point,radial_point] at h
      obtain ⟨hz,hz',htu⟩ := adjacent_faces p v w (c-p) hv hw hguard
        ss rr t u hss.1 hrr.1 (lt_of_le_of_lt ht.2 he) (lt_of_le_of_lt hu.2 he) h
      exact ⟨by simp [hsspoint,hrrpoint,hz,hz'],htu⟩
    · exact (independent_depths_disjoint _ _ c e R t u hR
        (hradius i s hs) (hradius j r hr) ht hu (hsep s hs r hr) h).elim

/-- The runtime radius obligation needs only finitely many vertex checks. -/
theorem certified_polygon_strip_injective {ι : Type*} (a b : ι → Space) (c : Space) (e R : ℝ)
    (hR : 0≤R) (he : e<1)
    (hn : ∀ i, cross (b i-a i) (c-a i)≠0)
    (hradius : ∀ i, l1 (c-a i)≤R ∧ l1 (c-b i)≤R)
    (hpairs : ∀ i j, i≠j → Corner (a i) (b i) (a j) (b j) c ∨
      ∀ s∈Set.Icc (0:ℝ) 1, ∀ r∈Set.Icc (0:ℝ) 1,
        2*(e*R)<l1 (blend s (a i) (b i)-blend r (a j) (b j)))
    (i j : ι) (s r t u : ℝ)
    (hs : s∈Set.Icc (0:ℝ) 1) (hr : r∈Set.Icc (0:ℝ) 1)
    (ht : t∈Set.Icc (0:ℝ) e) (hu : u∈Set.Icc (0:ℝ) e)
    (h : blend t (blend s (a i) (b i)) c=blend u (blend r (a j) (b j)) c) :
    blend s (a i) (b i)=blend r (a j) (b j) ∧ t=u :=
  certified_strip_injective a b c e R hR he hn
    (fun k z hz => radius_from_vertices _ _ _ _ _ (hradius k).1 (hradius k).2 hz)
    hpairs i j s r t u hs hr ht hu h

end
end JonesRec.SkeinUV.RadialCollar
#print axioms JonesRec.SkeinUV.RadialCollar.adjacent_faces
#print axioms JonesRec.SkeinUV.RadialCollar.face_injective
#print axioms JonesRec.SkeinUV.RadialCollar.independent_depths_disjoint
#print axioms JonesRec.SkeinUV.RadialCollar.certified_strip_injective
#print axioms JonesRec.SkeinUV.RadialCollar.separating_axis_bound
#print axioms JonesRec.SkeinUV.RadialCollar.minimum_of_optimal
#print axioms JonesRec.SkeinUV.RadialCollar.certified_polygon_strip_injective
#print axioms JonesRec.SkeinUV.RadialCollar.finite_dyadic_width
