import JonesRec.SkeinUV.SlideBasis
import JonesRec.SkeinUV.SegmentDistance
import JonesRec.SkeinUV.RadialCollar

/-! Whole-region clearance for the standard boundary collar and connector.
There are no sampled times: the radial depth and segment parameters are
arbitrary real numbers in their intervals. -/
namespace JonesRec.SkeinUV.SlideClearance
open SlideBasis
noncomputable section

def boundary (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧
  0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧
  (p.1=0 ∨ p.1=6 ∨ p.2.1=0 ∨ p.2.1=2 ∨ p.2.2=0 ∨ p.2.2=1)

def radial (p : Point) (t : ℝ) : Point :=
  ((1-t)*p.1+3*t,(1-t)*p.2.1+t,(1-t)*p.2.2+t/2)

def near (p q : Point) (r : ℝ) : Prop :=
  |p.1-q.1| ≤ r ∧ |p.2.1-q.2.1| ≤ r ∧ |p.2.2-q.2.2| ≤ r

/-- A fixed region containing a neighborhood of the entire boundary collar together with
the upper connector region. The actual thin swept tube is contained here. -/
def support : Set Point :=
  {q | (∃ p t, boundary p ∧ 0 ≤ t ∧ t ≤ 1/32 ∧ near q (radial p t) (1/64)) ∨
    5/8 < q.2.2}

theorem radial_tube_avoids_fixed (p q : Point) (t : ℝ)
    (hp : boundary p) (ht : 0 ≤ t ∧ t ≤ 1/32)
    (hq : near q (radial p t) (1/64)) : q ∉ fixed := by
  intro hf
  rcases hp with ⟨_,_,_,_,_,_,hp⟩
  rcases hf with ⟨hx0,hx1,hy0,hy1,hz⟩
  rcases hq with ⟨hx,hy,hzz⟩
  obtain ⟨hxa,hxb⟩ := abs_le.mp hx
  obtain ⟨hya,hyb⟩ := abs_le.mp hy
  obtain ⟨hza,hzb⟩ := abs_le.mp hzz
  dsimp [radial] at hxa hxb hya hyb hza hzb
  rcases hp with h|h|h|h|h|h
  · rw [h] at hxa hxb
    nlinarith [ht.1,ht.2]
  · rw [h] at hxa hxb
    nlinarith [ht.1,ht.2]
  · rw [h] at hya hyb
    nlinarith [ht.1,ht.2]
  · rw [h] at hya hyb
    nlinarith [ht.1,ht.2]
  · rw [h] at hza hzb
    nlinarith [ht.1,ht.2]
  · rw [h] at hza hzb
    nlinarith [ht.1,ht.2]

theorem connector_tube_avoids_fixed (p q : Point)
    (hp : 3/4 ≤ p.2.2) (hq : near q p (1/16)) : q ∉ fixed := by
  intro hf
  have h := (abs_le.mp hq.2.2).1
  have hz := hf.2.2.2.2
  linarith

theorem connector_tube_in_support (p q : Point)
    (hp : 3/4 ≤ p.2.2) (hq : near q p (1/16)) : q ∈ support := by
  right
  have h := (abs_le.mp hq.2.2).1
  linarith

theorem support_disjoint_fixed : Disjoint support fixed := by
  apply Set.disjoint_left.mpr
  intro q hq hf
  rcases hq with ⟨p,t,hp,h0,h1,hn⟩ | hz
  · exact radial_tube_avoids_fixed p q t hp ⟨h0,h1⟩ hn hf
  · have he := hf.2.2.2.2
    linarith

/-- A single whole-support result excludes every finite basis family. -/
theorem support_disjoint_copies (count : ℕ) : Disjoint support (copies count) :=
  support_disjoint_fixed.mono_right (copies_subset_fixed count)

open PolygonPerturbation

def pointVec (p : Point) : PolygonPerturbation.Space :=
  WithLp.toLp 2 ![p.1,p.2.1,p.2.2]

def centerVec : PolygonPerturbation.Space := WithLp.toLp 2 ![3,1,1/2]

/-- The runtime's rational radius bound holds over the entire box, not
only its boundary vertices. -/
theorem box_radius (p : Point)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 2 ∧
      0 ≤ p.2.2 ∧ p.2.2 ≤ 1) : ‖pointVec p-centerVec‖ ≤ 13/4 := by
  have hx := mul_nonneg hp.1 (sub_nonneg.mpr hp.2.1)
  have hy := mul_nonneg hp.2.2.1 (sub_nonneg.mpr hp.2.2.2.1)
  have hz := mul_nonneg hp.2.2.2.2.1 (sub_nonneg.mpr hp.2.2.2.2.2)
  have hs : ‖pointVec p-centerVec‖^2 =
      (p.1-3)^2+(p.2.1-1)^2+(p.2.2-1/2)^2 := by
    simpa [pointVec,centerVec,Fin.sum_univ_three] using
      (EuclideanSpace.real_norm_sq_eq (pointVec p-centerVec))
  nlinarith [norm_nonneg (pointVec p-centerVec)]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem radial_displacement (p center : V) (R depth t : ℝ)
    (hR : ‖center-p‖ ≤ R) (ht : 0 ≤ t ∧ t ≤ depth) :
    dist (blend t p center) p ≤ R*depth := by
  have he : blend t p center-p=t • (center-p) := by
    unfold blend
    module
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  exact (mul_le_mul_of_nonneg_left hR ht.1).trans
    (by nlinarith [mul_nonneg hR0 (sub_nonneg.mpr ht.2)])

/-- A tube around the complete swept edge avoids every protected point
with the checked margin. This includes all times and all points of the
edge and tube, rather than only the initial and final curves. -/
theorem swept_tube_avoids (a b a' b' obstacle q : V) (B time s : ℝ)
    (ha : dist a' a ≤ B) (hb : dist b' b ≤ B)
    (htime : time ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hsep : 2*B < dist (blend s a b) obstacle)
    (hq : dist q (blend s (blend time a a') (blend time b b')) ≤ B) :
    q ≠ obstacle := by
  intro he
  subst q
  have hm := moving_edge_bound a b a' b' B time s ha hb htime hs
  have htri := dist_triangle (blend s a b)
    (blend s (blend time a a') (blend time b b')) obstacle
  have hmr : dist (blend s a b)
      (blend s (blend time a a') (blend time b b')) ≤ B := by
    simpa only [dist_comm] using hm
  have hqr : dist (blend s (blend time a a') (blend time b b')) obstacle ≤ B := by
    simpa only [dist_comm] using hq
  linarith

/-- The numerical check `16*B^2 < d^2` leaves a strict `3*B` margin
after the whole radial push, and a strict `2*B` margin after one further
displacement of size at most `B` (a conversion or a surrounding tube). -/
theorem swept_clearance (a b a' b' obstacle q : V) (B time s : ℝ)
    (ha : dist a' a ≤ B) (hb : dist b' b ≤ B)
    (htime : time ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hsep : 4*B < dist (blend s a b) obstacle)
    (hq : dist q (blend s (blend time a a') (blend time b b')) ≤ B) :
    3*B < dist (blend s (blend time a a') (blend time b b')) obstacle ∧
    2*B < dist q obstacle := by
  have hm := moving_edge_bound a b a' b' B time s ha hb htime hs
  have hmr : dist (blend s a b)
      (blend s (blend time a a') (blend time b b')) ≤ B := by
    simpa only [dist_comm] using hm
  have htri := dist_triangle (blend s a b)
    (blend s (blend time a a') (blend time b b')) obstacle
  have h3 : 3*B < dist (blend s (blend time a a') (blend time b b')) obstacle := by
    linarith
  have ht := dist_triangle (blend s (blend time a a') (blend time b b')) q obstacle
  have hqr : dist (blend s (blend time a a') (blend time b b')) q ≤ B := by
    simpa only [dist_comm] using hq
  exact ⟨h3,by linarith⟩

/-- A second displacement of size `B`, such as the tube around a converted
collar point, still leaves a strict `B` margin. -/
theorem further_clearance (p q obstacle : V) (B : ℝ)
    (hp : 2*B < dist p obstacle) (hq : dist q p ≤ B) :
    B < dist q obstacle := by
  have ht := dist_triangle p q obstacle
  have hd : dist p q ≤ B := by simpa only [dist_comm] using hq
  linarith

section InnerProduct
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
open scoped RealInnerProductSpace

/-- Apply the exact KKT signs checked for each *complete* boundary edge
and puncture strand. No minimum-distance assertion is assumed: it follows
from the witness equations and the strict numerical check. -/
theorem certified_swept_clearance (a b a' b' c d q : W) (B s0 t0 time s t : ℝ)
    (hB : 0 ≤ B) (ha : dist a' a ≤ B) (hb : dist b' b ≤ B)
    (hgs : SegmentDistance.Optimal s0
      ⟪b-a,SegmentDistance.residual (a-c) (b-a) (d-c) s0 t0⟫)
    (hgt : SegmentDistance.Optimal t0
      (-⟪d-c,SegmentDistance.residual (a-c) (b-a) (d-c) s0 t0⟫))
    (hcheck : 16*B^2 < ‖SegmentDistance.residual (a-c) (b-a) (d-c) s0 t0‖^2)
    (htime : time ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hq : dist q (blend s (blend time a a') (blend time b b')) ≤ B) :
    3*B < dist (blend s (blend time a a') (blend time b b')) (blend t c d) ∧
    2*B < dist q (blend t c d) := by
  apply swept_clearance a b a' b' (blend t c d) q B time s ha hb htime hs
  · rw [dist_eq_norm,SegmentDistance.segment_residual]
    have hm : 4*(2*B)^2 <
        ‖SegmentDistance.residual (a-c) (b-a) (d-c) s0 t0‖^2 := by
      nlinarith [hcheck]
    have hh := SegmentDistance.separation_of_optimal (a-c) (b-a) (d-c)
      s0 t0 (2*B) (by linarith) hgs hgt hm s hs t ht
    linarith
  · exact hq
end InnerProduct

/-- The rejection guard on the fixed conversion tolerance is exactly what
is needed for a finite halving search. There is no arbitrary iteration cap. -/
theorem finite_clearance_depth (initial R E D : ℝ)
    (hi : 0 < initial) (hR : 0 < R) (_hE : 0 ≤ E)
    (hguard : 16*E^2 < D) :
    ∃ n : ℕ, 16*(max (R*(initial*(1/2:ℝ)^n)) E)^2 < D := by
  have hD : 0 < D := lt_of_le_of_lt (by positivity) hguard
  obtain ⟨n,hn⟩ := RadialCollar.finite_dyadic_width initial (2*R) D hi
    (by linarith) hD
  refine ⟨n,?_⟩
  rcases le_total E (R*(initial*(1/2:ℝ)^n)) with h|h
  · rw [max_eq_left h]
    nlinarith [hn]
  · rw [max_eq_right h]
    exact hguard

end
end JonesRec.SkeinUV.SlideClearance
#print axioms JonesRec.SkeinUV.SlideClearance.support_disjoint_copies
#print axioms JonesRec.SkeinUV.SlideClearance.swept_tube_avoids
#print axioms JonesRec.SkeinUV.SlideClearance.certified_swept_clearance
#print axioms JonesRec.SkeinUV.SlideClearance.finite_clearance_depth
#print axioms JonesRec.SkeinUV.SlideClearance.box_radius
#print axioms JonesRec.SkeinUV.SlideClearance.radial_displacement
#print axioms JonesRec.SkeinUV.SlideClearance.further_clearance
