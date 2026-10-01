import JonesRec.Holonomic.ProperEnvelope

/-! Multivariate polynomial numerators for the shared factorial envelope.
An affine Laurent monomial is represented by a positive/negative monomial
pair. Clearing the pair preserves the support walls; degree growth depends
on the offset interval length, not on the number of shift tuples. -/
namespace JonesRec.Holonomic
namespace MultivariateEnvelope
open MvPolynomial

variable {K σ : Type*} [Field K]

noncomputable def quantumBinomial (v : K) (t : ℤ)
    (P M : MvPolynomial σ K) : MvPolynomial σ K :=
  C (v ^ t) * P ^ 2 - C (v ^ (-t)) * M ^ 2

theorem quantumBinomial_degree (v : K) (t : ℤ) (P M : MvPolynomial σ K) (j : σ) :
    (quantumBinomial v t P M).degreeOf j ≤
      2 * max (P.degreeOf j) (M.degreeOf j) := by
  apply (degreeOf_sub_le j _ _).trans
  apply max_le
  · exact ((degreeOf_C_mul_le _ j _).trans (degreeOf_pow_le j P 2)).trans
      (Nat.mul_le_mul_left 2 (le_max_left _ _))
  · exact ((degreeOf_C_mul_le _ j _).trans (degreeOf_pow_le j M 2)).trans
      (Nat.mul_le_mul_left 2 (le_max_right _ _))

/-- The identity is polynomial after clearing; M may evaluate to zero. -/
theorem quantumBinomial_eval (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (P M : MvPolynomial σ K) (x : σ → K) (m t : ℤ)
    (hp : eval x P = v ^ m * eval x M) :
    eval x (quantumBinomial v t P M) =
      ((v-v⁻¹) * eval x P * eval x M) * QSeries.qn v (m+t) := by
  have hm := zpow_ne_zero m hv
  have ht := zpow_ne_zero t hv
  simp only [quantumBinomial, eval_sub, eval_mul, eval_C, eval_pow, hp,
    QSeries.qn, zpow_add₀ hv, zpow_neg, mul_inv_rev]
  generalize he : v-v⁻¹ = d at hd ⊢
  field_simp

noncomputable def multiplier (v : K) (P M : MvPolynomial σ K)
    (offset upper : ℤ) : MvPolynomial σ K :=
  ∏ i ∈ Finset.range (upper-offset).toNat,
    quantumBinomial v (offset+(i:ℤ)+1) P M

theorem multiplier_degree (v : K) (P M : MvPolynomial σ K)
    (offset upper : ℤ) (j : σ) :
    (multiplier v P M offset upper).degreeOf j ≤
      (upper-offset).toNat * (2 * max (P.degreeOf j) (M.degreeOf j)) := by
  apply (degreeOf_prod_le j _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (upper-offset).toNat,
        2 * max (P.degreeOf j) (M.degreeOf j) :=
      Finset.sum_le_sum (fun i _ => quantumBinomial_degree v _ P M j)
    _ = _ := by simp

theorem multiplier_eval (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (P M : MvPolynomial σ K) (x : σ → K) (m offset upper : ℤ)
    (hp : eval x P = v ^ m * eval x M) :
    eval x (multiplier v P M offset upper) =
      ((v-v⁻¹) * eval x P * eval x M) ^ (upper-offset).toNat *
        factorialMultiplier v m offset upper := by
  simp only [multiplier, map_prod, quantumBinomial_eval v hv hd P M x m _ hp,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    factorialMultiplier, add_assoc, mul_pow]

/-- The cleared polynomial represents the actual shifted reciprocal
factorial, including the support boundary. -/
theorem shifted_factorial_cleared (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (P M : MvPolynomial σ K) (x : σ → K) (m offset upper : ℤ)
    (hp : eval x P = v ^ m * eval x M) (ho : offset ≤ upper) :
    ((v-v⁻¹) * eval x P * eval x M) ^ (upper-offset).toNat *
      QSeries.rf v (m+offset) =
      eval x (multiplier v P M offset upper) * QSeries.rf v (m+upper) := by
  rw [multiplier_eval v hv hd P M x m offset upper hp,
    rf_common_envelope v hq m offset upper ho]
  ring

noncomputable def commonPolynomial (v : K) (P M : MvPolynomial σ K)
    (lower offset upper : ℤ) : MvPolynomial σ K :=
  (C (v-v⁻¹) * P * M) ^ (offset-lower).toNat * multiplier v P M offset upper

theorem commonPolynomial_degree (v : K) (P M : MvPolynomial σ K)
    (lower offset upper : ℤ) (hl : lower ≤ offset) (hu : offset ≤ upper) (j : σ) :
    (commonPolynomial v P M lower offset upper).degreeOf j ≤
      (upper-lower).toNat * (2 * max (P.degreeOf j) (M.degreeOf j)) := by
  have hc : (C (v-v⁻¹) * P * M).degreeOf j ≤
      2 * max (P.degreeOf j) (M.degreeOf j) := by
    have h := degreeOf_mul_le j (C (v-v⁻¹) * P) M
    have hP := degreeOf_C_mul_le P j (v-v⁻¹)
    have h1 := le_max_left (P.degreeOf j) (M.degreeOf j)
    have h2 := le_max_right (P.degreeOf j) (M.degreeOf j)
    omega
  have hp := (degreeOf_pow_le j (C (v-v⁻¹)*P*M) (offset-lower).toNat).trans
    (Nat.mul_le_mul_left _ hc)
  have hm := multiplier_degree v P M offset upper j
  have he : (offset-lower).toNat + (upper-offset).toNat = (upper-lower).toNat := by omega
  exact (degreeOf_mul_le j _ _).trans (by nlinarith)

theorem commonPolynomial_eval (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (P M : MvPolynomial σ K) (x : σ → K) (m lower offset upper : ℤ)
    (hp : eval x P = v ^ m * eval x M) (hl : lower ≤ offset) (hu : offset ≤ upper) :
    eval x (commonPolynomial v P M lower offset upper) =
      ((v-v⁻¹) * eval x P * eval x M) ^ (upper-lower).toNat *
        factorialMultiplier v m offset upper := by
  have he : (offset-lower).toNat + (upper-offset).toNat = (upper-lower).toNat := by omega
  simp only [commonPolynomial, eval_mul, eval_pow, eval_C,
    multiplier_eval v hv hd P M x m offset upper hp, ← mul_assoc, ← pow_add, he]

theorem commonPolynomial_rf (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (P M : MvPolynomial σ K) (x : σ → K) (m lower offset upper : ℤ)
    (hp : eval x P = v ^ m * eval x M) (hl : lower ≤ offset) (hu : offset ≤ upper) :
    eval x (commonPolynomial v P M lower offset upper) * QSeries.rf v (m+upper) =
      ((v-v⁻¹) * eval x P * eval x M) ^ (upper-lower).toNat *
        QSeries.rf v (m+offset) := by
  rw [commonPolynomial_eval v hv hd P M x m lower offset upper hp hl hu,
    rf_common_envelope v hq m offset upper hu, mul_assoc]

/-- Degree bounds for an actual product of cleared factorial atoms. -/
theorem product_commonPolynomial_degree {α : Type*} (s : Finset α) (v : K)
    (P M : α → MvPolynomial σ K) (lower offset upper : α → ℤ)
    (hl : ∀ a ∈ s, lower a ≤ offset a) (hu : ∀ a ∈ s, offset a ≤ upper a) (j : σ) :
    (∏ a ∈ s, commonPolynomial v (P a) (M a) (lower a) (offset a) (upper a)).degreeOf j ≤
      ∑ a ∈ s, (upper a-lower a).toNat * (2 * max ((P a).degreeOf j) ((M a).degreeOf j)) := by
  apply (degreeOf_prod_le j s _).trans
  exact Finset.sum_le_sum (fun a ha => commonPolynomial_degree v _ _ _ _ _ (hl a ha) (hu a ha) j)

/-- Shared denominator and envelope for an actual factorial product. -/
theorem product_commonPolynomial_rf {α : Type*} (s : Finset α) (v : K)
    (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (P M : α → MvPolynomial σ K) (x : σ → K) (m lower offset upper : α → ℤ)
    (hp : ∀ a ∈ s, eval x (P a) = v ^ (m a) * eval x (M a))
    (hl : ∀ a ∈ s, lower a ≤ offset a) (hu : ∀ a ∈ s, offset a ≤ upper a) :
    eval x (∏ a ∈ s, commonPolynomial v (P a) (M a) (lower a) (offset a) (upper a)) *
      (∏ a ∈ s, QSeries.rf v (m a+upper a)) =
      (∏ a ∈ s, ((v-v⁻¹)*eval x (P a)*eval x (M a)) ^ (upper a-lower a).toNat) *
        ∏ a ∈ s, QSeries.rf v (m a+offset a) := by
  rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  exact commonPolynomial_rf v hv hd hq _ _ x _ _ _ _ (hp a ha) (hl a ha) (hu a ha)

end MultivariateEnvelope

namespace AffineMonomial
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

noncomputable def monomialOf (e : Fin r → ℕ) : MvPolynomial (Fin r) K :=
  monomial (Finsupp.equivFunOnFinite.symm e) 1

theorem monomialOf_degree (e : Fin r → ℕ) (j : Fin r) :
    (monomialOf (K := K) e).degreeOf j = e j := by
  simp [monomialOf, degreeOf_monomial_eq _ _ (one_ne_zero : (1 : K) ≠ 0)]

theorem product_powers (v : K) (hv : v ≠ 0) (n : Fin r → ℤ) (e : Fin r → ℕ)
    (s : Finset (Fin r)) :
    (∏ j ∈ s, (v ^ (n j)) ^ (e j)) = v ^ (∑ j ∈ s, (e j : ℤ) * n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hv]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem monomialOf_eval (v : K) (hv : v ≠ 0) (n : Index r) (e : Fin r → ℕ) :
    eval (fun j => v ^ (n j)) (monomialOf e) = v ^ (∑ j, (e j : ℤ) * n j) := by
  rw [monomialOf, eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simpa using product_powers v hv n e Finset.univ

noncomputable def positive (v : K) (a : AffineIndex r) : MvPolynomial (Fin r) K :=
  C (v ^ a.constant) * monomialOf (fun j => (a.coeff j).toNat)

noncomputable def negative (a : AffineIndex r) : MvPolynomial (Fin r) K :=
  monomialOf (fun j => (-a.coeff j).toNat)

/-- Exact affine Laurent-monomial interpretation of the positive/negative
polynomial pair, derived from integer coefficients rather than assumed. -/
theorem positive_eval (v : K) (hv : v ≠ 0) (a : AffineIndex r) (n : Index r) :
    eval (fun j => v ^ (n j)) (positive v a) =
      v ^ a.eval n * eval (fun j => v ^ (n j)) (negative a) := by
  simp only [positive, negative, eval_mul, eval_C, monomialOf_eval v hv,
    ← zpow_add₀ hv, AffineIndex.eval, AffineIndex.linear]
  congr 1
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h := Int.toNat_sub_toNat_neg (a.coeff j)
  have h' : a.coeff j + ((-a.coeff j).toNat : ℤ) = ((a.coeff j).toNat : ℤ) := by omega
  rw [← add_mul, h']

theorem positive_degree (v : K) (a : AffineIndex r) (j : Fin r) :
    (positive v a).degreeOf j ≤ (a.coeff j).toNat :=
  (degreeOf_C_mul_le _ j _).trans (le_of_eq (monomialOf_degree _ j))

theorem negative_degree (a : AffineIndex r) (j : Fin r) :
    (negative (K := K) a).degreeOf j = (-a.coeff j).toNat := monomialOf_degree _ j

theorem pair_degree (v : K) (a : AffineIndex r) (j : Fin r) :
    max ((positive v a).degreeOf j) ((negative (K := K) a).degreeOf j) ≤
      (a.coeff j).natAbs := by
  have h := Int.toNat_add_toNat_neg_eq_natAbs (a.coeff j)
  have hp := positive_degree v a j
  have hn := negative_degree (K := K) a j
  omega

end AffineMonomial
end JonesRec.Holonomic
