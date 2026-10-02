import Mathlib

/-! Assembly for a finite-sum certificate whose interior flux is regular only
below the moving endpoint. Short shifted tails are retained explicitly.
The hypotheses concern the presented summands, not an assumed recurrence of F. -/
namespace JonesRec.Ore.MovingBoundary
variable {K : Type*} [CommRing K]

theorem shifted_sum_split (F : ℕ → K) (w : ℕ → ℕ → K)
    (hsource : ∀ n, F n = ∑ k ∈ Finset.range (n+1), w n k)
    (a : ℕ → K) (n r : ℕ) :
    (∑ d ∈ Finset.range (r+1), a d*F (n+d)) =
      (∑ k ∈ Finset.range n, ∑ d ∈ Finset.range (r+1), a d*w (n+d) k) +
      ∑ d ∈ Finset.range (r+1), a d*
        ∑ t ∈ Finset.range (d+1), w (n+d) (n+t) := by
  calc
    _ = ∑ d ∈ Finset.range (r+1),
        ((∑ k ∈ Finset.range n, a d*w (n+d) k) +
          a d*∑ t ∈ Finset.range (d+1), w (n+d) (n+t)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hsource,show n+d+1=n+(d+1) by omega,Finset.sum_range_add,mul_add,
        Finset.mul_sum]
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_comm]

/-- Interior telescoping plus an explicitly cancelled shifted upper tail
proves all-index annihilation. Neither a recurrence for F nor finite samples
are premises. No value of the rational interior flux above n is required. -/
theorem annihilates_of_certificate (F : ℕ → K) (w flux : ℕ → ℕ → K)
    (hsource : ∀ n, F n = ∑ k ∈ Finset.range (n+1), w n k)
    (r : ℕ) (a : ℕ → ℕ → K)
    (hinterior : ∀ n k, k < n →
      (∑ d ∈ Finset.range (r+1), a n d*w (n+d) k) = flux n (k+1)-flux n k)
    (hlower : ∀ n, flux n 0=0)
    (hupper : ∀ n, flux n n +
      (∑ d ∈ Finset.range (r+1), a n d*
        ∑ t ∈ Finset.range (d+1), w (n+d) (n+t))=0) :
    ∀ n, (∑ d ∈ Finset.range (r+1), a n d*F (n+d))=0 := by
  intro n
  rw [shifted_sum_split F w hsource (a n) n r]
  have hi : (∑ k ∈ Finset.range n, ∑ d ∈ Finset.range (r+1),
      a n d*w (n+d) k) = flux n n := by
    calc
      _ = ∑ k ∈ Finset.range n, (flux n (k+1)-flux n k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hinterior n k (Finset.mem_range.mp hk)
      _ = flux n n := by rw [Finset.sum_range_sub,hlower,sub_zero]
  rw [hi]
  exact hupper n

#print axioms annihilates_of_certificate
end JonesRec.Ore.MovingBoundary
