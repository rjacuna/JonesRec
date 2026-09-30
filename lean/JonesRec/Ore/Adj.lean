import JonesRec.Ore.Skew

/-!
# The adjoint inside `R[E; σ]`, without a Laurent ring

`adj a P = ∑_{i ≤ a} σ^{a-i}(pᵢ) E^{a-i}` is `E^a ι(P)`, where `ι(p E^i) = E^{-i} p` is the anti-involution of the
Laurent ring; the powers of `E` are pushed through so that only `σ^k`, `k ≥ 0`, occurs.  It is an anti-homomorphism
up to a twist of coefficients, so an order-`1` LEFT factor `Y` of `P` gives the order-`1` RIGHT factor `adj 1 Y` of
`adj r P`: the step of `certify_minimal.py` that searches right factors of the adjoint.  This is the fallback for
left factors of order `1` in case only order-`1` candidate lists are formalised; the Plücker system
(`JonesRec/Ore/Pluecker.lean`) avoids it.

**Headlines** (namespace `JonesRec.Ore.Adj`; `R` a commutative semiring).
* `adj a`, `coeff_adj`, `twist a` (`σ^a` on coefficients, a ring hom).
* `adj_mul`: `adj (a + b) (Y * G) = twist a (adj b G) * adj a Y` for `Y` of order `≤ a` and `G` of order `≤ b`.
* `exactOrd_adj`: `adj a Y` has exact order `a` when `Y.coeff 0 ≠ 0` (over a field).
* `adj_rightFactor`: `adj a Y` right-divides `adj (a + b) (Y * G)`.
-/

namespace JonesRec.Ore.Adj

open SkewPolynomial Multiplicative JonesRec.Ore

variable {R : Type*} [CommSemiring R] [MulSemiringAction (Multiplicative ℕ) R]

omit [MulSemiringAction (Multiplicative ℕ) R] in
lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SkewPolynomial R) (i : ℕ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, SkewPolynomial.coeff_add, ih]

/-- The adjoint at order `a`: `adj a P = ∑_{i ≤ a} σ^{a-i}(pᵢ) E^{a-i}`, as an additive map. -/
noncomputable def adj (a : ℕ) : SkewPolynomial R →+ SkewPolynomial R where
  toFun P := ∑ i ∈ Finset.range (a + 1), monomial (a - i) (ofAdd (a - i) • P.coeff i)
  map_zero' := by simp [monomial_zero_right]
  map_add' P Q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SkewPolynomial.coeff_add, smul_add, monomial_add]

omit [MulSemiringAction (Multiplicative ℕ) R] in
/-- A skew polynomial of order `≤ a` is the sum of its monomials. -/
lemma eq_sum_monomial {Y : SkewPolynomial R} {a : ℕ} (hY : OrdLT Y (a + 1)) :
    Y = ∑ i ∈ Finset.range (a + 1), monomial i (Y.coeff i) := by
  classical
  ext k
  rw [coeff_finset_sum]
  simp only [coeff_monomial]
  by_cases hk : k < a + 1
  · rw [Finset.sum_eq_single k (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_range.2 hk) h), if_pos rfl]
  · rw [hY k (by omega), Finset.sum_eq_zero fun j hj => if_neg (by simp at hj; omega)]

lemma adj_monomial {a i : ℕ} (hi : i ≤ a) (y : R) :
    adj a (monomial i y) = monomial (a - i) (ofAdd (a - i) • y) := by
  classical
  show ∑ j ∈ Finset.range (a + 1), monomial (a - j) (ofAdd (a - j) • (monomial i y).coeff j) = _
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj; rw [if_neg (Ne.symm hj), smul_zero, monomial_zero_right]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma coeff_adj (a : ℕ) (P : SkewPolynomial R) (k : ℕ) :
    (adj a P).coeff k = if k ≤ a then ofAdd k • P.coeff (a - k) else 0 := by
  classical
  show (∑ i ∈ Finset.range (a + 1), monomial (a - i) (ofAdd (a - i) • P.coeff i)).coeff k = _
  rw [coeff_finset_sum]
  simp only [coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single (a - k)]
    · rw [if_pos (by omega), show a - (a - k) = k by omega]
    · intro j hj hjk; rw [if_neg (by simp at hj; omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · exact Finset.sum_eq_zero fun j hj => if_neg (by simp at hj; omega)

/-- `σ^a` applied to the coefficients (a ring hom, since `σ^a` commutes with `σ`). -/
noncomputable def twist (a : ℕ) : SkewPolynomial R →+* SkewPolynomial R :=
  mapRingHom (MulSemiringAction.toRingHom (Multiplicative ℕ) R (ofAdd a)) fun x => by
    simp only [MulSemiringAction.toRingHom_apply, ← mul_smul, mul_comm]

lemma twist_monomial (a j : ℕ) (c : R) : twist a (monomial j c) = monomial j (ofAdd a • c) :=
  mapRingHom_monomial _ _ j c

/-- **The adjoint is an anti-homomorphism up to a twist**: `adj (a + b) (Y * G) = σ^a(adj b G) * adj a Y` for `Y` of
order `≤ a` and `G` of order `≤ b`. -/
theorem adj_mul {Y G : SkewPolynomial R} {a b : ℕ} (hY : OrdLT Y (a + 1)) (hG : OrdLT G (b + 1)) :
    adj (a + b) (Y * G) = twist a (adj b G) * adj a Y := by
  have hL : adj (a + b) (Y * G) = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      adj (a + b) (monomial i (Y.coeff i) * monomial j (G.coeff j)) := by
    conv_lhs => rw [eq_sum_monomial hY, eq_sum_monomial hG, Finset.sum_mul_sum]
    simp only [map_sum]
  have hR : twist a (adj b G) * adj a Y = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      twist a (adj b (monomial j (G.coeff j))) * adj a (monomial i (Y.coeff i)) := by
    conv_lhs => rw [eq_sum_monomial hY, eq_sum_monomial hG]
    simp only [map_sum]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [monomial_mul_monomial, adj_monomial (by omega), adj_monomial (by omega), adj_monomial (by omega),
    twist_monomial, monomial_mul_monomial, φ_iterate_apply, φ_iterate_apply]
  have he : a + b - (i + j) = b - j + (a - i) := by omega
  rw [he, smul_mul', ← mul_smul, ← mul_smul, ← mul_smul, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add, mul_comm]
  congr 3; congr 1; omega

/-- The top coefficient of `adj a Y` is `σ^a(Y₀)`: `adj a Y` has exact order `a` when `Y.coeff 0 ≠ 0` (over a
division ring). -/
theorem exactOrd_adj {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F] {Y : SkewPolynomial F}
    {a : ℕ} (h0 : Y.coeff 0 ≠ 0) : ExactOrd (adj a Y) a := by
  refine ⟨fun k hk => by rw [coeff_adj, if_neg (by omega)], ?_⟩
  rw [coeff_adj, if_pos le_rfl, Nat.sub_self]
  exact smul_ne_zero' a h0

/-- **Left factors become right factors of the adjoint.**  If `P = Y * G` with `Y` of order `≤ a` and `G` of order
`≤ b`, then `adj a Y` right-divides `adj (a + b) P`. -/
theorem adj_rightFactor {Y G P : SkewPolynomial R} {a b : ℕ} (hY : OrdLT Y (a + 1)) (hG : OrdLT G (b + 1))
    (hP : P = Y * G) : ∃ Q, adj (a + b) P = Q * adj a Y :=
  ⟨twist a (adj b G), by rw [hP, adj_mul hY hG]⟩

end JonesRec.Ore.Adj
