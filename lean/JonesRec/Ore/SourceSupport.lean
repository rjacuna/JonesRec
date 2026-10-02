import Mathlib

/-! Exact finite-support simplifications used by the source producer.
A common index among lower and upper factorial bounds pins a sum to that
index; failing any bound gives zero. No endpoint is discarded. -/
namespace JonesRec.Ore.SourceSupport
variable {K : Type*} [AddCommMonoid K]

/-- If a candidate is both a lower and an upper constraint, the finite
interval is either its singleton or empty. -/
theorem pinned_interval (L U z : ℤ) (hzL : z ≤ L) (hUz : U ≤ z) (f : ℤ → K) :
    ∑ k ∈ Finset.Icc L U, f k = if L ≤ z ∧ z ≤ U then f z else 0 := by
  by_cases h : L ≤ z ∧ z ≤ U
  · have hL : L = z := by omega
    have hU : U = z := by omega
    simp [h,hL,hU]
  · have he : Finset.Icc L U = ∅ := by
      ext k
      simp only [Finset.mem_Icc]
      constructor
      · intro hk; omega
      · intro hk; simp at hk
    simp [he,h]

/-- Closing-channel equality removes a summation binder but retains the
membership guard, including every support and parity constraint in S. -/
theorem terminal_channel [DecidableEq ι] (S : Finset ι) (z : ι) (f : ι → K) :
    (∑ k ∈ S, if k = z then f k else 0) = if z ∈ S then f z else 0 := by
  exact Finset.sum_ite_eq' S z f

#print axioms pinned_interval
#print axioms terminal_channel
end JonesRec.Ore.SourceSupport
