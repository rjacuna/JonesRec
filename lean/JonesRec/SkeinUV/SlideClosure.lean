import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! Literal boundary-path composition in `slide_geometry.close_pair`.
A closed polygon has an implicit final edge. Connector vertices here are
its interior vertices; the two endpoints belong to the boundary paths. -/
namespace JonesRec.SkeinUV.SlideClosure
universe u v
variable {α : Type u} {β : Type v}

/-- Edges traversed from a starting vertex through a list of subsequent vertices. -/
def walk (p : α) : List α → List (α × α)
  | [] => []
  | q::qs => (p,q)::walk q qs

/-- The closing edge is implicit in the runtime's closed vertex lists. -/
def cycle : List α → List (α × α)
  | [] => []
  | p::ps => walk p (ps++[p])

/-- Boundary vertices after rotation to the first cut. `between` lies between
P and Q, and `outside` is the other boundary arc without its endpoints. -/
structure Cut (α : Type u) where
  p : α
  q : α
  between : List α
  outside : List α

namespace Cut

def boundary (c : Cut α) : List α := c.p::c.between++c.q::c.outside
def a (c : Cut α) : List α := c.p::c.between++[c.q]
def b (c : Cut α) : List α := c.q::c.outside++[c.p]
def left (c : Cut α) (connector : List α) : List α := c.a++connector
def right (c : Cut α) (connector : List α) : List α := c.b++connector.reverse

def map (f : α → β) (c : Cut α) : Cut β :=
  ⟨f c.p,f c.q,c.between.map f,c.outside.map f⟩

@[simp] theorem map_a (f : α → β) (c : Cut α) : (c.map f).a=c.a.map f := by
  simp [map,a]
@[simp] theorem map_b (f : α → β) (c : Cut α) : (c.map f).b=c.b.map f := by
  simp [map,b]

/-- One common cylinder map and push depth commute with both closures. -/
@[simp] theorem map_left (f : α → β) (c : Cut α) (g : List α) :
    (c.map f).left (g.map f)=(c.left g).map f := by simp [left]
@[simp] theorem map_right (f : α → β) (c : Cut α) (g : List α) :
    (c.map f).right (g.map f)=(c.right g).map f := by simp [right]

end Cut

theorem walk_split (p q : α) (xs ys : List α) :
    walk p (xs++q::ys)=walk p (xs++[q])++walk q ys := by
  induction xs generalizing p with
  | nil => simp [walk]
  | cons x xs ih => simp [walk,ih]

/-- The complete boundary is the two complementary paths, with no missing
junction or extra connector edge. -/
theorem boundary_edges (c : Cut α) :
    cycle c.boundary=walk c.p (c.between++[c.q])++walk c.q (c.outside++[c.p]) := by
  simp only [Cut.boundary,cycle,List.append_assoc,List.cons_append]
  exact walk_split _ _ _ _

/-- L = a · γ, including both endpoint edges of γ. -/
theorem left_edges (c : Cut α) (g : List α) :
    cycle (c.left g)=walk c.p (c.between++[c.q])++walk c.q (g++[c.p]) := by
  simp only [Cut.left,Cut.a,List.cons_append,List.append_assoc,cycle]
  exact walk_split _ _ _ _

/-- R = b · γ⁻¹, including both endpoint edges of the reversed γ. -/
theorem right_edges (c : Cut α) (g : List α) :
    cycle (c.right g)=walk c.q (c.outside++[c.p])++walk c.p (g.reverse++[c.q]) := by
  simp only [Cut.right,Cut.b,List.cons_append,List.append_assoc,cycle]
  exact walk_split _ _ _ _

/-- Both closures have the same connector, traversed in opposite directions. -/
theorem connector_reverse (p q : α) (g : List α) :
    (q::g++[p]).reverse=p::g.reverse++[q] := by simp

/-- A cut at arbitrary ordered indices is represented by the literal
prefix/middle/suffix decomposition of the boundary list. -/
def fromParts (before between after : List α) (p q : α) : Cut α :=
  ⟨p,q,between,after++before⟩

@[simp] theorem fromParts_boundary (before between after : List α) (p q : α) :
    (fromParts before between after p q).boundary=
      p::between++q::(after++before) := rfl

/-- The first literal slice in `slide_with_certificate`. -/
theorem slice_a (before between after : List α) (p q : α) :
    ((before ++ (p :: (between ++ (q :: after)))).drop before.length).take (between.length+2)=
      (fromParts before between after p q).a := by
  rw [List.drop_left]
  change (p :: (between ++ q::after)).take (between.length+2)=p::(between++[q])
  have he : between.length+2=(p::between).length+1 := by simp
  rw [he]
  simpa only [List.cons_append,List.take_succ_cons,List.take_zero] using
    (List.take_length_add_append (l₁ := p::between) (l₂ := q::after) 1)

/-- The second literal slice wraps around the end of the vertex list. -/
theorem slice_b (before between after : List α) (p q : α) :
    (before ++ (p :: (between ++ (q :: after)))).drop (before.length+between.length+1) ++
      (before ++ (p :: (between ++ (q :: after)))).take (before.length+1)=
      (fromParts before between after p q).b := by
  rw [show before.length+between.length+1=before.length+(between.length+1) by omega]
  rw [List.drop_length_add_append]
  have hd : (p::(between++q::after)).drop (between.length+1)=q::after := by
    simp only [List.drop_succ_cons,List.drop_left]
  rw [hd,List.take_length_add_append]
  simp [fromParts,Cut.b,List.append_assoc]


namespace Runtime
abbrev Point := ℚ × ℚ × ℚ

/-- The two literal interior connector vertices in Python's `close_pair`. -/
def connector (p q : Point) : List Point :=
  [(q.1+1/1000000,q.2.1,3/4),(p.1+2/1000000,p.2.1,3/4)]

/-- The pure endpoint/height-checked construction performed by `close_pair`.
Python raises on `none`; it returns these lists on `some`. -/
def closePair (a b : List Point) : Option (List Point × List Point) := do
  let p ← a.head?
  let q ← a.getLast?
  let r ← b.head?
  let s ← b.getLast?
  if p=s ∧ q=r ∧ 3/4≤p.2.2 ∧ 3/4≤q.2.2 then
    let g := connector p q
    some (a++g,b++g.reverse)
  else none

/-- Matching endpoints follow from complementary cuts, rather than being
assumed independently for the left and right output arrays. -/
theorem closePair_cuts (c : Cut Point)
    (hp : 3/4≤c.p.2.2) (hq : 3/4≤c.q.2.2) :
    closePair c.a c.b=some (c.left (connector c.p c.q),c.right (connector c.p c.q)) := by
  have ha : c.a.getLast?=some c.q := by
    change ((c.p::c.between)++[c.q]).getLast?=some c.q
    exact List.getLast?_concat
  have hb : c.b.getLast?=some c.p := by
    change ((c.q::c.outside)++[c.p]).getLast?=some c.p
    exact List.getLast?_concat
  have hap : c.a.head?=some c.p := rfl
  have hbq : c.b.head?=some c.q := rfl
  simp only [closePair,hap,hbq,ha,hb,Option.bind_some]
  simp [hp,hq,Cut.left,Cut.right]
end Runtime

end JonesRec.SkeinUV.SlideClosure
#print axioms JonesRec.SkeinUV.SlideClosure.left_edges
#print axioms JonesRec.SkeinUV.SlideClosure.right_edges
#print axioms JonesRec.SkeinUV.SlideClosure.Cut.map_right

#print axioms JonesRec.SkeinUV.SlideClosure.Runtime.closePair_cuts

#print axioms JonesRec.SkeinUV.SlideClosure.slice_a
#print axioms JonesRec.SkeinUV.SlideClosure.slice_b
