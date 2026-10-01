import JonesRec.Holonomic.ProperMultivariateEnvelope
import JonesRec.Holonomic.ProperNumeratorEnvelope

/-! Boundary-safe common envelopes for products of numerator factorials.
The defect is retained as an explicit finite sum of products, every one of
which contains at least one affine boundary strip. -/
namespace JonesRec.Holonomic.NumeratorProductBoundary
open MvPolynomial
variable {K σ α : Type*} [Field K] [DecidableEq α]

noncomputable def commonPolynomial (v : K) (P M : MvPolynomial σ K)
    (lower offset upper : ℤ) : MvPolynomial σ K :=
  (C (v-v⁻¹) * P * M) ^ (upper-offset).toNat *
    MultivariateEnvelope.multiplier v P M lower offset

theorem commonPolynomial_eval (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (P M : MvPolynomial σ K) (x : σ → K) (m lower offset upper : ℤ)
    (hp : eval x P = v ^ m * eval x M) (hl : lower ≤ offset) (hu : offset ≤ upper) :
    eval x (commonPolynomial v P M lower offset upper) =
      ((v-v⁻¹) * eval x P * eval x M) ^ (upper-lower).toNat *
        factorialMultiplier v m lower offset := by
  have he : (upper-offset).toNat + (offset-lower).toNat = (upper-lower).toNat := by omega
  simp only [commonPolynomial, eval_mul, eval_pow, eval_C,
    MultivariateEnvelope.multiplier_eval v hv hd P M x m lower offset hp,
    ← mul_assoc, ← pow_add, he]

theorem commonPolynomial_degree (v : K) (P M : MvPolynomial σ K)
    (lower offset upper : ℤ) (hl : lower ≤ offset) (hu : offset ≤ upper) (j : σ) :
    (commonPolynomial v P M lower offset upper).degreeOf j ≤
      (upper-lower).toNat * (2 * max (P.degreeOf j) (M.degreeOf j)) := by
  have hc : (C (v-v⁻¹) * P * M).degreeOf j ≤ 2 * max (P.degreeOf j) (M.degreeOf j) := by
    have h := degreeOf_mul_le j (C (v-v⁻¹) * P) M
    have hP := degreeOf_C_mul_le P j (v-v⁻¹)
    have h1 := le_max_left (P.degreeOf j) (M.degreeOf j)
    have h2 := le_max_right (P.degreeOf j) (M.degreeOf j)
    omega
  have hp := (degreeOf_pow_le j (C (v-v⁻¹)*P*M) (upper-offset).toNat).trans
    (Nat.mul_le_mul_left _ hc)
  have hm := MultivariateEnvelope.multiplier_degree v P M lower offset j
  have he : (upper-offset).toNat + (offset-lower).toNat = (upper-lower).toNat := by omega
  exact (degreeOf_mul_le j _ _).trans (by nlinarith)

noncomputable def interior (v : K) (m lower offset : ℤ) :=
  factorialZ v (m+lower) * factorialMultiplier v m lower offset

noncomputable def boundaryTerm (v : K) (I T : Finset α) (m lower offset : α → ℤ) : K :=
  (∏ t ∈ T, numeratorDefect v (m t) (lower t) (offset t)) *
    ∏ t ∈ I \ T, interior v (m t) (lower t) (offset t)

noncomputable def boundary (v : K) (I : Finset α) (m lower offset : α → ℤ) : K := by
  classical
  exact ∑ T ∈ I.powerset.erase ∅, boundaryTerm v I T m lower offset

/-- The decomposition is exact everywhere. No positivity or nonvanishing
hypothesis is needed to split off the boundary contribution. -/
theorem product_eq_interior_add_boundary (v : K) (I : Finset α)
    (m lower offset : α → ℤ) :
    (∏ t ∈ I, factorialZ v (m t+offset t)) =
      (∏ t ∈ I, interior v (m t) (lower t) (offset t)) + boundary v I m lower offset := by
  classical
  have he : ∀ t, factorialZ v (m t+offset t) =
      numeratorDefect v (m t) (lower t) (offset t) + interior v (m t) (lower t) (offset t) := by
    intro t
    simp only [numeratorDefect, interior]
    ring
  simp_rw [he]
  rw [Finset.prod_add]
  have hsum := Finset.add_sum_erase I.powerset
    (fun T => boundaryTerm v I T m lower offset) (by simp : ∅ ∈ I.powerset)
  simpa [boundary, boundaryTerm] using hsum.symm

/-- Every nonzero correction contains a concrete numerator strip. This is
the witness consumed by dimension-reducing affine-boundary summation. -/
theorem boundaryTerm_has_strip (v : K) (I T : Finset α) (m lower offset : α → ℤ)
    (hT : T ∈ I.powerset.erase ∅) (hl : ∀ t ∈ I, lower t ≤ offset t)
    (hne : boundaryTerm v I T m lower offset ≠ 0) :
    ∃ t ∈ T, -offset t ≤ m t ∧ m t < -lower t := by
  classical
  have htne : T ≠ ∅ := Finset.ne_of_mem_erase hT
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr htne
  have hsub : T ⊆ I := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
  have hprod : (∏ t ∈ T, numeratorDefect v (m t) (lower t) (offset t)) ≠ 0 :=
    (mul_ne_zero_iff.mp hne).1
  exact ⟨t, ht, numeratorDefect_support v _ _ _ (hl t (hsub ht))
    ((Finset.prod_ne_zero_iff.mp hprod) t ht)⟩

/-- A shared polynomial envelope represents the full product minus its
explicit boundary. Its clearing factor is only a monomial scalar power. -/
theorem product_commonPolynomial (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (I : Finset α) (P M : α → MvPolynomial σ K) (x : σ → K)
    (m lower offset upper : α → ℤ)
    (hp : ∀ t ∈ I, eval x (P t) = v ^ m t * eval x (M t))
    (hl : ∀ t ∈ I, lower t ≤ offset t) (hu : ∀ t ∈ I, offset t ≤ upper t) :
    eval x (∏ t ∈ I, commonPolynomial v (P t) (M t) (lower t) (offset t) (upper t)) *
        (∏ t ∈ I, factorialZ v (m t+lower t)) =
      (∏ t ∈ I, ((v-v⁻¹)*eval x (P t)*eval x (M t)) ^ (upper t-lower t).toNat) *
        ((∏ t ∈ I, factorialZ v (m t+offset t)) - boundary v I m lower offset) := by
  rw [product_eq_interior_add_boundary v I m lower offset, add_sub_cancel_right, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t ht
  rw [commonPolynomial_eval v hv hd _ _ x _ _ _ _ (hp t ht) (hl t ht) (hu t ht)]
  simp only [interior]
  ring

end JonesRec.Holonomic.NumeratorProductBoundary
#print axioms JonesRec.Holonomic.NumeratorProductBoundary.product_commonPolynomial
#print axioms JonesRec.Holonomic.NumeratorProductBoundary.boundaryTerm_has_strip
