import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Lean.Elab.Tactic.Omega

/-! Pointwise finite-window propagation, independent of sequence-germ and
specialization infrastructure. Public theorem names are preserved. -/
namespace JonesRec.Ore

/-- A nonzero leading coefficient propagates a zero window forwards.
Order zero is included: its window is empty. -/
theorem zero_tail_of_window {K : Type*} [Field K]
    (u : ℕ → K) (d N₀ : ℕ) (a : ℕ → ℕ → K)
    (hrec : ∀ N, N₀ ≤ N → ∑ i ∈ Finset.range (d + 1), a i N * u (N + i) = 0)
    (hlc : ∀ N, N₀ ≤ N → a d N ≠ 0)
    (hwin : ∀ j < d, u (N₀ + j) = 0) :
    ∀ N, N₀ ≤ N → u N = 0 := by
  have tail : ∀ t, u (N₀ + t) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t < d
      · exact hwin t ht
      · have hd : d ≤ t := by omega
        have hr := hrec (N₀ + (t - d)) (by omega)
        rw [Finset.sum_range_succ] at hr
        have hz : ∑ i ∈ Finset.range d, a i (N₀ + (t - d)) *
            u (N₀ + (t - d) + i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hu := ih (t - d + i) (by omega)
          rw [Nat.add_assoc, hu, mul_zero]
        rw [hz, zero_add] at hr
        have hu := (mul_eq_zero.mp hr).resolve_left (hlc _ (by omega))
        simpa only [show N₀ + (t - d) + d = N₀ + t by omega] using hu
  intro N hN
  simpa only [show N₀ + (N - N₀) = N by omega] using tail (N - N₀)

/-- To obtain pointwise annihilation, additionally check the finite prefix.
No backwards propagation through singularities is assumed. -/
theorem zero_of_window_and_prefix {K : Type*} [Field K]
    (u : ℕ → K) (d N₀ : ℕ) (a : ℕ → ℕ → K)
    (hrec : ∀ N, N₀ ≤ N → ∑ i ∈ Finset.range (d + 1), a i N * u (N + i) = 0)
    (hlc : ∀ N, N₀ ≤ N → a d N ≠ 0)
    (hwin : ∀ j < d, u (N₀ + j) = 0)
    (hprefix : ∀ N < N₀, u N = 0) : ∀ N, u N = 0 := by
  intro N
  by_cases hN : N < N₀
  · exact hprefix N hN
  · exact zero_tail_of_window u d N₀ a hrec hlc hwin N (by omega)

end JonesRec.Ore
