import JonesRec.Ore.ZeroWindow

/-! Finite-sum certificates for constructive q-holonomicity.
A producer must supply the summand identity AND the support/boundary proof.
This theorem never drops moving-boundary terms implicitly. -/
namespace JonesRec.Ore.Telescoping
variable {K : Type*} [Field K]

/-- A finite telescoping identity yields a scalar recurrence.
`bound N` must cover every shifted summand occurring in the recurrence. -/
theorem inhomogeneous_of_certificate
    (F : ℕ → K) (summand boundary : ℕ → ℕ → K)
    (bound : ℕ → ℕ) (r start : ℕ) (a : ℕ → ℕ → K)
    (hrepresentation : ∀ N, start ≤ N → ∀ i ≤ r,
      F (N + i) = ∑ k ∈ Finset.range (bound N), summand (N + i) k)
    (hcertificate : ∀ N, start ≤ N → ∀ k < bound N,
      ∑ i ∈ Finset.range (r + 1), a i N * summand (N + i) k =
        boundary N (k + 1) - boundary N k)
    :
    ∀ N, start ≤ N → ∑ i ∈ Finset.range (r + 1), a i N * F (N + i) =
      boundary N (bound N) - boundary N 0 := by
  intro N hN
  calc
    _ = ∑ i ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (bound N),
        a i N * summand (N + i) k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrepresentation N hN i (by have := Finset.mem_range.mp hi; omega), Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (bound N), ∑ i ∈ Finset.range (r + 1),
        a i N * summand (N + i) k := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (bound N), (boundary N (k + 1) - boundary N k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hcertificate N hN k (Finset.mem_range.mp hk)
    _ = boundary N (bound N) - boundary N 0 := Finset.sum_range_sub _ _

/-- Homogeneous specialization, requiring equal endpoint values. -/
theorem recurrence_of_certificate
    (F : ℕ → K) (summand boundary : ℕ → ℕ → K)
    (bound : ℕ → ℕ) (r start : ℕ) (a : ℕ → ℕ → K)
    (hrepresentation : ∀ N, start ≤ N → ∀ i ≤ r,
      F (N + i) = ∑ k ∈ Finset.range (bound N), summand (N + i) k)
    (hcertificate : ∀ N, start ≤ N → ∀ k < bound N,
      ∑ i ∈ Finset.range (r + 1), a i N * summand (N + i) k =
        boundary N (k + 1) - boundary N k)
    (hboundary : ∀ N, start ≤ N → boundary N (bound N) = boundary N 0) :
    ∀ N, start ≤ N → ∑ i ∈ Finset.range (r + 1), a i N * F (N + i) = 0 := by
  intro N hN
  rw [inhomogeneous_of_certificate F summand boundary bound r start a
    hrepresentation hcertificate N hN, hboundary N hN, sub_self]

/-- Homogenize a proved rational boundary by a first-order operator.
No division by the boundary is needed, so its zeros cause no new exception. -/
theorem homogenize_boundary (residual h : ℕ → K) (start : ℕ)
    (hrec : ∀ N, start ≤ N → residual N = h N) :
    ∀ N, start ≤ N →
      h N * residual (N + 1) - h (N + 1) * residual N = 0 := by
  intro N hN
  rw [hrec N hN, hrec (N + 1) (by omega)]
  ring

/-- The whole initial segment through the regular window certifies zero. -/
theorem zero_of_certificate
    (F : ℕ → K) (summand boundary : ℕ → ℕ → K)
    (bound : ℕ → ℕ) (r start : ℕ) (a : ℕ → ℕ → K)
    (hrepresentation : ∀ N, start ≤ N → ∀ i ≤ r,
      F (N + i) = ∑ k ∈ Finset.range (bound N), summand (N + i) k)
    (hcertificate : ∀ N, start ≤ N → ∀ k < bound N,
      ∑ i ∈ Finset.range (r + 1), a i N * summand (N + i) k =
        boundary N (k + 1) - boundary N k)
    (hboundary : ∀ N, start ≤ N → boundary N (bound N) = boundary N 0)
    (hlc : ∀ N, start ≤ N → a r N ≠ 0)
    (hvalues : ∀ N < start + r, F N = 0) : ∀ N, F N = 0 := by
  apply zero_of_window_and_prefix F r start a
    (recurrence_of_certificate F summand boundary bound r start a
      hrepresentation hcertificate hboundary) hlc
  · intro j hj
    exact hvalues _ (by omega)
  · intro N hN
    exact hvalues N (by omega)

#print axioms zero_of_certificate
end JonesRec.Ore.Telescoping
