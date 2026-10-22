import JonesRec.SkeinUV.SlideBasis
import JonesRec.SkeinUV.SegmentDistance

/-! Finite rational separation checks for candidate attaching ribbons.
A separating axis certifies disjoint *complete* real segments; sampling is
not used. These checks do not yet certify a regular neighborhood of the
attaching arc, framing transport, or an isotopy after handle attachment.
This module deliberately does not define full slide validity.
-/
namespace JonesRec.SkeinUV.SlidePolygon
open SlideBasis
noncomputable section

abbrev QP := ℚ × ℚ
abbrev RP := ℝ × ℝ

def sub (a b : QP) : QP := (a.1-b.1,a.2-b.2)
def dot (a b : QP) : ℚ := a.1*b.1+a.2*b.2
def perpendicular (a : QP) : QP := (-a.2,a.1)
def cast (a : QP) : RP := (a.1,a.2)
def along (a b : QP) (t : ℝ) : RP :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2+t*b.2)
def project (n : QP) (a : RP) : ℝ := (n.1:ℝ)*a.1+(n.2:ℝ)*a.2

def axisSeparates (n a b c d : QP) : Prop :=
  max (dot n a) (dot n b) < min (dot n c) (dot n d) ∨
  max (dot n c) (dot n d) < min (dot n a) (dot n b)

instance (n a b c d : QP) : Decidable (axisSeparates n a b c d) := by
  unfold axisSeparates
  infer_instance

def axes (a b c d : QP) : List QP :=
  [sub b a,sub d c,perpendicular (sub b a),perpendicular (sub d c)]

def separated (a b c d : QP) : Bool :=
  (axes a b c d).any (fun n => decide (axisSeparates n a b c d))

theorem project_along (n a b : QP) (t : ℝ) :
    project n (along a b t)=(1-t)*(dot n a:ℝ)+t*(dot n b:ℝ) := by
  simp only [project,along,dot, Rat.cast_add,Rat.cast_mul]
  ring

theorem axis_sound (n a b c d : QP) (h : axisSeparates n a b c d)
    (s t : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    along a b s≠along c d t := by
  intro he
  have he' := congrArg (project n) he
  rw [project_along,project_along] at he'
  have hab := SegmentDistance.convex_scalar_between (dot n a:ℝ) (dot n b:ℝ) s hs
  have hcd := SegmentDistance.convex_scalar_between (dot n c:ℝ) (dot n d:ℝ) t ht
  rcases h with h|h
  · have h' : max (dot n a:ℝ) (dot n b:ℝ) < min (dot n c:ℝ) (dot n d:ℝ) := by
      exact_mod_cast h
    linarith [hab.2,hcd.1]
  · have h' : max (dot n c:ℝ) (dot n d:ℝ) < min (dot n a:ℝ) (dot n b:ℝ) := by
      exact_mod_cast h
    linarith [hcd.2,hab.1]

theorem separated_sound (a b c d : QP) (h : separated a b c d=true)
    (s t : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    along a b s≠along c d t := by
  obtain ⟨n,_,hn⟩ := List.any_eq_true.mp h
  exact axis_sound n a b c d (of_decide_eq_true hn) s t hs ht

def edge (points : List QP) (i : ℕ) : QP × QP :=
  (points.getD i (0,0),points.getD ((i+1)%points.length) (0,0))

def boundarySeparated (points : List QP) : Bool :=
  (List.range points.length).all fun i => (List.range points.length).all fun j =>
    if i=j ∨ (i+1)%points.length=j ∨ (j+1)%points.length=i then true
    else separated (edge points i).1 (edge points i).2 (edge points j).1 (edge points j).2

theorem boundarySeparated_sound (points : List QP) (h : boundarySeparated points=true)
    (i j : ℕ) (hi : i<points.length) (hj : j<points.length)
    (hn : ¬(i=j ∨ (i+1)%points.length=j ∨ (j+1)%points.length=i))
    (s t : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    along (edge points i).1 (edge points i).2 s≠
      along (edge points j).1 (edge points j).2 t := by
  have ha := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  have hb := List.all_eq_true.mp ha j (List.mem_range.mpr hj)
  rw [if_neg hn] at hb
  exact separated_sound _ _ _ _ hb s t hs ht

def windingEdge (point a b : QP) : ℤ :=
  let cross := (b.1-a.1)*(point.2-a.2)-(b.2-a.2)*(point.1-a.1)
  if a.2≤point.2 ∧ point.2<b.2 ∧ 0<cross then 1
  else if b.2≤point.2 ∧ point.2<a.2 ∧ cross<0 then -1 else 0

def winding (points : List QP) (point : QP) : ℤ :=
  ((List.range points.length).map fun i =>
    windingEdge point (edge points i).1 (edge points i).2).sum

def translated (points : List QP) (k : ℤ) : List QP :=
  points.map fun p => (p.1,p.2+6*k)

def listsSeparated (left right : List QP) : Bool :=
  (List.range left.length).all fun i => (List.range right.length).all fun j =>
    separated (edge left i).1 (edge left i).2 (edge right j).1 (edge right j).2


end
end JonesRec.SkeinUV.SlidePolygon
#print axioms JonesRec.SkeinUV.SlidePolygon.separated_sound
#print axioms JonesRec.SkeinUV.SlidePolygon.boundarySeparated_sound
