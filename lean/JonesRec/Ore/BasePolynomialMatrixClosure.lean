import JonesRec.Ore.BasePolynomialMatrix

namespace JonesRec.Ore.BasePolynomialMatrix
open Polynomial
noncomputable section
variable {R σ ι : Type*} [CommRing R]

/-- Polynomial scalar combinations preserve the common internal-monomial
enclosure, even though their base-parameter degrees may increase. -/
theorem support_scalar_sum (I : Finset ι) (c : ι → Polynomial R)
    (p : ι → Polynomial (MvPolynomial σ R)) (S : Finset (σ →₀ ℕ))
    (hp : ∀ i ∈ I, ∀ k, ((p i).coeff k).support ⊆ S) (k : ℕ) :
    ((∑ i ∈ I, (c i).map MvPolynomial.C * p i).coeff k).support ⊆ S := by
  intro e he
  by_contra hn
  have hz : ∀ i ∈ I, entry (p i) e = 0 := by
    intro i hi
    ext l
    rw [entry_coeff, Polynomial.coeff_zero]
    exact MvPolynomial.notMem_support_iff.mp (fun h => hn (hp i hi l h))
  have hz' : entry (∑ i ∈ I, (c i).map MvPolynomial.C * p i) e = 0 := by
    rw [entry_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [entry_map_mul, hz i hi, mul_zero]
  have h := congrArg (fun q : Polynomial R => q.coeff k) hz'
  rw [entry_coeff, Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp he) h

end
end JonesRec.Ore.BasePolynomialMatrix
