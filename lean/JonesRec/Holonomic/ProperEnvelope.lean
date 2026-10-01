import JonesRec.Holonomic.ProperTerm

/-! Common envelopes for families of reciprocal factorial shifts.
The envelope is chosen once per factorial atom, not once per shift tuple.
Identities hold at support walls, with no division by a summand. -/
namespace JonesRec.Holonomic
open JonesRec.QSeries
variable {K : Type*} [Field K]

noncomputable def factorialMultiplier (v : K) (m offset upper : ℤ) : K :=
  ∏ j ∈ Finset.range (upper - offset).toNat,
    qn v (m + offset + (j : ℤ) + 1)

/-- Every shift below one common upper offset factors through the same
reciprocal factorial. This includes negative arguments and zero values. -/
theorem rf_common_envelope (v : K)
    (hv : ∀ m : ℤ, 0 ≤ m → qn v (m + 1) ≠ 0)
    (m offset upper : ℤ) (h : offset ≤ upper) :
    rf v (m + offset) = factorialMultiplier v m offset upper * rf v (m + upper) := by
  have he : m + offset + ((upper - offset).toNat : ℤ) = m + upper := by omega
  simpa only [factorialMultiplier, he] using
    rf_shift_nat v hv (m + offset) (upper - offset).toNat

/-- Products of factorial atoms share one envelope across an entire family
of shifts. The number of factors in a multiplier is the sum of offset gaps,
so constructing the envelope does not multiply budgets by the family size. -/
theorem factorial_family_common_envelope {α ι : Type*}
    (s : Finset α) (v : K)
    (hv : ∀ m : ℤ, 0 ≤ m → qn v (m + 1) ≠ 0)
    (base upper : α → ℤ) (offset : ι → α → ℤ)
    (h : ∀ i a, a ∈ s → offset i a ≤ upper a) (i : ι) :
    (∏ a ∈ s, rf v (base a + offset i a)) =
      (∏ a ∈ s, factorialMultiplier v (base a) (offset i a) (upper a)) *
        ∏ a ∈ s, rf v (base a + upper a) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  exact rf_common_envelope v hv _ _ _ (h i a ha)

/-- An exact multiplier relation immediately gives a relation between the
shifted terms, even at zeros of their common envelope. -/
theorem relation_of_common_envelope {ι : Type*} (s : Finset ι)
    (c p f : ι → K) (envelope : K)
    (hf : ∀ i ∈ s, f i = p i * envelope)
    (hp : ∑ i ∈ s, c i * p i = 0) : ∑ i ∈ s, c i * f i = 0 := by
  calc
    _ = (∑ i ∈ s, c i * p i) * envelope := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hf i hi, mul_assoc]
    _ = 0 := by rw [hp, zero_mul]

open Polynomial

/-- A cleared q-integer is a quadratic polynomial in the affine monomial.
Its degree does not grow with the offset. -/
noncomputable def quantumBinomial (v : K) (t : ℤ) : K[X] :=
  C (v ^ t) * X ^ 2 - C (v ^ (-t))

theorem quantumBinomial_degree (v : K) (t : ℤ) :
    (quantumBinomial v t).natDegree ≤ 2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by simp)
  · simp

theorem quantumBinomial_eval (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (m t : ℤ) :
    (quantumBinomial v t).eval (v ^ m) =
      ((v-v⁻¹) * v ^ m) * qn v (m+t) := by
  have hm := zpow_ne_zero m hv
  have ht := zpow_ne_zero t hv
  simp only [quantumBinomial, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
    qn, zpow_add₀ hv, zpow_neg, mul_inv_rev]
  generalize he : v-v⁻¹ = d at hd ⊢
  field_simp

noncomputable def factorialMultiplierPolynomial (v : K) (offset upper : ℤ) : K[X] :=
  ∏ j ∈ Finset.range (upper-offset).toNat,
    quantumBinomial v (offset+(j : ℤ)+1)

theorem factorialMultiplierPolynomial_degree (v : K) (offset upper : ℤ) :
    (factorialMultiplierPolynomial v offset upper).natDegree ≤
      2 * (upper-offset).toNat := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (upper-offset).toNat, 2 :=
      Finset.sum_le_sum (fun j _ => quantumBinomial_degree v _)
    _ = _ := by simp [Nat.mul_comm]

/-- One polynomial numerator and a monomial clearing factor represent the
entire factorial multiplier. Its proved degree is linear in the offset gap. -/
theorem factorialMultiplierPolynomial_eval (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (m offset upper : ℤ) :
    (factorialMultiplierPolynomial v offset upper).eval (v ^ m) =
      ((v-v⁻¹) * v ^ m) ^ (upper-offset).toNat *
        factorialMultiplier v m offset upper := by
  simp only [factorialMultiplierPolynomial, eval_prod,
    quantumBinomial_eval v hv hd, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, factorialMultiplier, add_assoc, mul_pow]

/-- Pad each shifted multiplier to one common monomial clearing factor.
Only the offset interval matters, not the number of shifts in the family. -/
noncomputable def commonFactorialPolynomial (v : K) (lower offset upper : ℤ) : K[X] :=
  (C (v-v⁻¹) * X) ^ (offset-lower).toNat *
    factorialMultiplierPolynomial v offset upper

theorem commonFactorialPolynomial_degree (v : K) (lower offset upper : ℤ)
    (hl : lower ≤ offset) (hu : offset ≤ upper) :
    (commonFactorialPolynomial v lower offset upper).natDegree ≤
      2 * (upper-lower).toNat := by
  have hb : (C (v-v⁻¹) * X : K[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp)
  have hp : ((C (v-v⁻¹) * X : K[X]) ^ (offset-lower).toNat).natDegree ≤
      (offset-lower).toNat := by
    exact (natDegree_pow_le).trans (by nlinarith)
  have h := natDegree_mul_le (p := (C (v-v⁻¹) * X : K[X]) ^ (offset-lower).toNat)
    (q := factorialMultiplierPolynomial v offset upper)
  have hq := factorialMultiplierPolynomial_degree v offset upper
  have he : (offset-lower).toNat + (upper-offset).toNat = (upper-lower).toNat := by omega
  unfold commonFactorialPolynomial
  omega

theorem commonFactorialPolynomial_eval (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (m lower offset upper : ℤ)
    (hl : lower ≤ offset) (hu : offset ≤ upper) :
    (commonFactorialPolynomial v lower offset upper).eval (v ^ m) =
      ((v-v⁻¹) * v ^ m) ^ (upper-lower).toNat *
        factorialMultiplier v m offset upper := by
  have he : (offset-lower).toNat + (upper-offset).toNat = (upper-lower).toNat := by omega
  simp only [commonFactorialPolynomial, eval_mul, eval_pow, eval_C, eval_X,
    factorialMultiplierPolynomial_eval v hv hd, ← mul_assoc, ← pow_add, he]

/-- Uniform polynomial representation for every shift in an interval, with
the same clearing factor and envelope. All factorial support walls remain. -/
theorem commonFactorialPolynomial_rf (v : K) (hv : v ≠ 0)
    (hd : v-v⁻¹ ≠ 0) (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (m lower offset upper : ℤ) (hl : lower ≤ offset) (hu : offset ≤ upper) :
    (commonFactorialPolynomial v lower offset upper).eval (v ^ m) * rf v (m+upper) =
      ((v-v⁻¹) * v ^ m) ^ (upper-lower).toNat * rf v (m+offset) := by
  rw [commonFactorialPolynomial_eval v hv hd _ _ _ _ hl hu,
    rf_common_envelope v hq m offset upper hu, mul_assoc]

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.factorial_family_common_envelope
