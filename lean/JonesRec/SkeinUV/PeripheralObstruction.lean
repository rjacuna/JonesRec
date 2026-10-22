import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! An exact obstruction to identifying every output of the current fixed
homothety with a peripheral curve. Source enumeration is recorded separately
in `validation/peripheral-obstruction-2026-10-21.json`: `knot(1997, 1)[19]`
is `sourceVertex`, and its closing edge is the entire left puncture strand.
This file proves the collision itself, not that Python enumeration. -/
namespace JonesRec.SkeinUV.PeripheralObstruction

abbrev Point := ℚ × ℚ × ℚ

/-- The coordinate formula in `le_geometry.shrunk`, at its default epsilon. -/
def fixedShrink (p : Point) : Point :=
  ((1 - 1/1000) * p.1 + (1/1000) * 3,
   (1 - 1/1000) * p.2.1 + (1/1000) * 1,
   (1 - 1/1000) * p.2.2 + (1/1000) * (1/2))

def sourceVertex : Point := (997/999, 1, 1)

def OnLeftStrand (p : Point) : Prop :=
  p.1 = 1 ∧ p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1

theorem exact_collision :
    fixedShrink sourceVertex = (1, 1, 1999/2000) := by
  norm_num [fixedShrink, sourceVertex]

theorem collision_in_strand_interior :
    OnLeftStrand (fixedShrink sourceVertex) ∧
      0 < (fixedShrink sourceVertex).2.2 ∧ (fixedShrink sourceVertex).2.2 < 1 := by
  norm_num [OnLeftStrand, fixedShrink, sourceVertex]

/-- Any polygon containing the actual source vertex fails the necessary
disjointness condition after the default homothety. Later appending a helix
does not remove this vertex. -/
theorem contains_collision (vertices : List Point) (h : sourceVertex ∈ vertices) :
    ∃ p ∈ vertices.map fixedShrink, OnLeftStrand p := by
  exact ⟨fixedShrink sourceVertex, List.mem_map.mpr ⟨sourceVertex, h, rfl⟩,
    collision_in_strand_interior.1⟩

end JonesRec.SkeinUV.PeripheralObstruction

#print axioms JonesRec.SkeinUV.PeripheralObstruction.contains_collision
