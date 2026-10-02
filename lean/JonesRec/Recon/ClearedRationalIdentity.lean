import JonesRec.Recon.PackedModularCircuit

/-! A proposed common denominator is verified term by term. The producer's
cleared numerators are never trusted, and no product of all denominators is
needed. All original denominator nonvanishing premises remain explicit. -/
namespace JonesRec.Recon.ClearedRationalIdentity
open PolynomialCircuit

/-- The cross identity validating one proposed cleared numerator. -/
def crossTerm {r : ℕ} (num den common cleared : Expr r) : Expr r :=
  .add (.mul num common) (.mul (.int (-1)) (.mul cleared den))

/-- Validated clearing plus a zero cleared sum proves the rational sum zero. -/
theorem sum_eq_zero_of_cross {m r : ℕ} {K : Type*} [Field K]
    (xs : Fin r → K) (num den cleared : Fin m → Expr r) (common : Expr r)
    (hden : ∀ i, eval xs (den i) ≠ 0) (hcommon : eval xs common ≠ 0)
    (hcross : ∀ i, eval xs (crossTerm (num i) (den i) common (cleared i)) = 0)
    (hsum : ∑ i, eval xs (cleared i) = 0) :
    ∑ i, eval xs (num i)/eval xs (den i) = 0 := by
  have hi (i : Fin m) : eval xs (num i)/eval xs (den i) =
      eval xs (cleared i)/eval xs common := by
    apply (div_eq_div_iff (hden i) hcommon).2
    have h := hcross i
    simp only [crossTerm,eval,Int.cast_neg,Int.cast_one,neg_one_mul] at h
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
  simp_rw [hi]
  rw [← Finset.sum_div,hsum,zero_div]

/-- Each common-denominator cross identity is certified with its own packed
polynomial check, allowing independent degree and coefficient-height budgets. -/
theorem sum_eq_zero_of_checks {m r : ℕ}
    (num den cleared : Fin m → Expr r) (common : Expr r)
    (L base : Fin m → ℕ) (ms : Fin m → List ℕ) (fuel : Fin m → ℕ)
    (hchecks : ∀ i, check (crossTerm (num i) (den i) common (cleared i))
      (L i) (base i) (ms i) (fuel i) = true)
    {K : Type*} [Field K] (xs : Fin r → K)
    (hden : ∀ i, eval xs (den i) ≠ 0) (hcommon : eval xs common ≠ 0)
    (hsum : ∑ i, eval xs (cleared i) = 0) :
    ∑ i, eval xs (num i)/eval xs (den i) = 0 :=
  sum_eq_zero_of_cross xs num den cleared common hden hcommon
    (fun i => check_sound _ _ _ _ _ (hchecks i) xs) hsum

end JonesRec.Recon.ClearedRationalIdentity
