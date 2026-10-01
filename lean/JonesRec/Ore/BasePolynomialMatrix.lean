import JonesRec.Ore.BoundedClearedRelations

/-! Coefficient transposition for base-parameter polynomial matrices.
The outer polynomial variable is the base parameter; multivariate variables
are the internal shift monomials. Extracting those monomials preserves the
outer degree, allowing bounded minors to control base-parameter degrees. -/
namespace JonesRec.Ore.BasePolynomialMatrix
open Polynomial
noncomputable section
variable {R σ : Type*} [CommRing R]

/-- Transpose one internal monomial into a polynomial in the base parameter. -/
def entry (p : Polynomial (MvPolynomial σ R)) (e : σ →₀ ℕ) : Polynomial R :=
  ∑ k ∈ p.support, monomial k (MvPolynomial.coeff e (p.coeff k))

@[simp] theorem entry_coeff (p : Polynomial (MvPolynomial σ R)) (e : σ →₀ ℕ) (k : ℕ) :
    (entry p e).coeff k = MvPolynomial.coeff e (p.coeff k) := by
  classical
  simp only [entry, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · simp [Polynomial.notMem_support_iff.mp hk]

theorem entry_degree (p : Polynomial (MvPolynomial σ R)) (e : σ →₀ ℕ) :
    (entry p e).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]

theorem entry_map_mul (p : Polynomial (MvPolynomial σ R)) (c : Polynomial R)
    (e : σ →₀ ℕ) :
    entry (c.map MvPolynomial.C * p) e = c * entry p e := by
  ext k
  simp only [entry_coeff, Polynomial.coeff_mul, Polynomial.coeff_map,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]

theorem entry_sum {ι : Type*} (I : Finset ι) (p : ι → Polynomial (MvPolynomial σ R))
    (e : σ →₀ ℕ) : entry (∑ i ∈ I, p i) e = ∑ i ∈ I, entry (p i) e := by
  ext k
  simp only [entry_coeff, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]

/-- A coefficient support enclosure and column count produce a nonzero
relation with a base-degree budget. The relation is in the original nested
polynomial ring, not merely in its extracted matrix. -/
theorem exists_bounded_relation
    {K ι : Type*} [Field K] [Fintype ι]
    (f : Polynomial R →+* K) (hf : Function.Injective f)
    (p : ι → Polynomial (MvPolynomial σ R)) (S : Finset (σ →₀ ℕ))
    (hs : ∀ i k, ((p i).coeff k).support ⊆ S)
    (hcard : S.card < Fintype.card ι) (w : ℕ)
    (hw : ∀ i, (p i).natDegree ≤ w) :
    ∃ c : ι → Polynomial R, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤ Fintype.card ι*w) ∧
      ∑ i, (c i).map MvPolynomial.C * p i = 0 := by
  classical
  obtain ⟨c,hc,hd,hr⟩ := JonesRec.Ore.exists_bounded_kernel_of_card f hf
    (fun (e : S) i => entry (p i) e.val) (by simpa using hcard) w
    (fun e i => (entry_degree (p i) e.val).trans (hw i))
  refine ⟨c,hc,hd,?_⟩
  apply Polynomial.ext
  intro k
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ S
  · have hr' : (∑ i, c i * entry (p i) e) = 0 := by
      simpa only [mul_comm] using hr ⟨e,he⟩
    have h := congrArg (fun q : Polynomial R => q.coeff k) hr'
    simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, ← entry_coeff, entry_map_mul] using h
  · have hz : ∀ i, entry (p i) e = 0 := by
      intro i
      ext l
      rw [entry_coeff, Polynomial.coeff_zero]
      apply MvPolynomial.notMem_support_iff.mp
      exact fun h => he (hs i l h)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
      MvPolynomial.coeff_sum, ← entry_coeff, entry_map_mul, hz, mul_zero]
    simp

end
end JonesRec.Ore.BasePolynomialMatrix
