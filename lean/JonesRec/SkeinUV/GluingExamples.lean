import JonesRec.SkeinUV.Gluing
import Mathlib.Tactic.NormNum

/-! A collision fixture: two different states have the same loop channel.
This tests grouping by channel, not dropping all but the last state. -/
namespace JonesRec.SkeinUV.Gluing.Examples

def ch (s : Fin 3) : Fin 2 := if s.val = 0 then 0 else 1
def norms (s : Fin 3) : ℚ := if s.val = 0 then 2 else if s.val = 1 then 3 else 5
def left (s : Fin 3) : ℚ := if s.val = 1 then 2 else 1
def right (s : Fin 3) : ℚ := if s.val = 0 then 4 else if s.val = 1 then 5 else 7
def eigen (c : Fin 2) : ℚ := if c.val = 0 then 7 else 11

theorem same_channel_adds : weights ch norms left right 1 = 65 := by
  norm_num [weights, ch, norms, left, right, Fin.sum_univ_succ]

theorem zero_loops : moment ch norms left right eigen 0 = 73 := by
  norm_num [moment, weights, ch, norms, left, right, eigen, Fin.sum_univ_succ]

theorem two_loops : moment ch norms left right eigen 2 = 8257 := by
  norm_num [moment, weights, ch, norms, left, right, eigen, Fin.sum_univ_succ]

theorem overwriting_channel_is_wrong : weights ch norms left right 1 ≠ 35 := by
  rw [same_channel_adds]
  norm_num

end JonesRec.SkeinUV.Gluing.Examples
#print axioms JonesRec.SkeinUV.Gluing.Examples.two_loops
#print axioms JonesRec.SkeinUV.Gluing.Examples.overwriting_channel_is_wrong
