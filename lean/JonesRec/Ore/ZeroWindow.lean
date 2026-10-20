import JonesRec.Ore.Seq
import JonesRec.Ore.ZeroWindowCore

/-!
# Finite zero windows

For H = B F, a certified identity T B = U P and pointwise P F = 0
supply T H = 0. A zero window of length ord T beyond leading-coefficient
singularities proves H = 0 on that tail. A germ equality alone cannot
justify checking any particular finite window.

Display convention: Q F(N) = q^N F(N), E F(N) = F(N+1).
The left cofactor in P = T B is called T, not Q.
-/

namespace JonesRec.Ore

/-- The finite-window criterion in the germ semantics of minimality. -/
theorem germ_eq_zero_of_window {K : Type*} [Field K]
    (u : ℕ → K) (d N₀ : ℕ) (a : ℕ → ℕ → K)
    (hrec : ∀ N, N₀ ≤ N → ∑ i ∈ Finset.range (d + 1), a i N * u (N + i) = 0)
    (hlc : ∀ N, N₀ ≤ N → a d N ≠ 0)
    (hwin : ∀ j < d, u (N₀ + j) = 0) : (u : Gm K) = 0 := by
  rw [germ_eq_zero_iff, Filter.eventually_atTop]
  exact ⟨N₀, fun N hN => zero_tail_of_window u d N₀ a hrec hlc hwin N hN⟩


end JonesRec.Ore
