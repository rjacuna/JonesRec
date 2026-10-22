import JonesRec.SkeinUV.FuseLocal
import Mathlib.Tactic.NormNum

namespace JonesRec.SkeinUV.FuseLocal.Examples

theorem split_fixture : split 1 2 [9,2,3,8,7] = (([9],[8,7]),[2,3]) := rfl
example : join (([9],[8,7]),[2,3]) = [9,2,3,8,7] := rfl
example : replace [2,3] 0 5 = [5,3] := rfl
example : replace [2,3] 1 5 = [2,5] := rfl

/-- Stage zero uses the first block color and the next old path channel. -/
theorem first_parameters : parameters 99 [10,11,12] ([7],[8]) 0 [2,3] =
    ⟨7,10,2,11,3⟩ := rfl
/-- The final stage uses the newly fused prefix and the external terminal. -/
theorem last_parameters : parameters 99 [10,11,12] ([7],[8]) 1 [5,3] =
    ⟨7,5,3,12,8⟩ := rfl
/-- An empty outer prefix falls back to the original first boundary color. -/
example : parameters 99 [10,11] ([],[8]) 0 [2] = ⟨99,10,2,11,8⟩ := rfl

/-- Repeated target labels must sum their contributions, not overwrite them. -/
example : Frontier.collect ([([5,3],2),([5,3],3)] : List (List ℕ × ℤ)) =
    Finsupp.single [5,3] 5 := by
  simp [Frontier.collect, ← Finsupp.single_add]

example : Frontier.collect ([([5,3],2),([5,3],-2)] : List (List ℕ × ℤ)) = 0 := by
  simp [Frontier.collect, ← Finsupp.single_add]

/-- Different prefix/suffix groups cannot collide when the slice sizes agree. -/
example : join (([9],[8]),[2,3]) ≠ join (([7],[8]),[2,3]) := by decide

example : integerCandidates 1 1 2 2 = [0,2] := by decide
example : integerCandidates 0 1 4 1 = [] := by decide

example (fallback : ℕ) (outside : Key ℕ)
    (candidates : ℕ → ℕ → ℕ → ℕ → List ℕ)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ) (f : List ℕ →₀ ℚ) :
    groupMap fallback [1] outside candidates coefficient f = f := by
  simp [groupMap, sequenceMap]

end JonesRec.SkeinUV.FuseLocal.Examples
#print axioms JonesRec.SkeinUV.FuseLocal.Examples.split_fixture
#print axioms JonesRec.SkeinUV.FuseLocal.Examples.first_parameters
#print axioms JonesRec.SkeinUV.FuseLocal.Examples.last_parameters
