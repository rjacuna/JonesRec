import Mathlib

/-!
# Skew polynomials: order, right division, products, coefficientwise maps

Mathlib's `SkewPolynomial R` is `R[E; φ]` with `E * a = φ(a) * E`, where `φ = ofAdd 1 • ·` comes from a
`MulSemiringAction (Multiplicative ℕ) R`; so `E ^ n * a = (ofAdd n • a) * E ^ n`.  Mathlib provides the ring, the
monomials and the coefficients, but no degree, division or `map`.  This file adds what the annihilator theory
(`JonesRec/Ore/Ann.lean`) and the reductions `q ↦ g`, `q ↦ 1` need, phrased through predicates on coefficients rather
than a `WithBot ℕ` degree.

* `OrdLT p m`: every coefficient of index `≥ m` vanishes, i.e. `p = 0` or `ord p < m`.  `ExactOrd p s`: `p` has
  order exactly `s` (`OrdLT p (s + 1)` and `p.coeff s ≠ 0`); `exists_exactOrd`, `ExactOrd.unique`.
* `coeff_mul`: `(p * q).coeff j = ∑_{i ≤ j} p.coeff i * (ofAdd i • q.coeff (j - i))`.  Consequences:
  `OrdLT.mul`, the top coefficient `coeff_mul_top` (`(p * q).coeff (m + n) = p.coeff m * (ofAdd m • q.coeff n)`) and
  the bottom one `coeff_mul_zero` (`(p * q).coeff 0 = p.coeff 0 * q.coeff 0`).
* Over a division ring the twist is injective, which is all that is needed for: `exists_rightDiv` (right division by
  an element of exact order `m` leaves a remainder of order `< m`), `ExactOrd.mul` (orders add), no zero divisors
  (`mul_ne_zero'`), and `ExactOrd.le_of_mul` (a right factor of an element of order `r` has order `≤ r`).
* `mapRingHom f hf`: the coefficientwise map `R[E; φ] →+* S[E; φ]` along a ring hom `f` that commutes with the twist
  (`hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a`); `coeff_mapRingHom`.
* `trivialEquiv htriv : SkewPolynomial R ≃+* R[X]` when the action is trivial (`htriv : ∀ g a, g • a = a`), with
  `E ↦ X`: at `q = 1` the operator ring becomes the commutative polynomial ring in `L`.
-/

namespace JonesRec.Ore

open SkewPolynomial Multiplicative

/-! ## Order predicates -/

section Order

variable {R : Type*} [Semiring R]

/-- Every coefficient of index `≥ m` vanishes (`p = 0` or `ord p < m`). -/
def OrdLT (p : SkewPolynomial R) (m : ℕ) : Prop := ∀ i, m ≤ i → p.coeff i = 0

/-- `p` has order exactly `s`: no coefficient beyond `s`, and a nonzero coefficient at `s`. -/
def ExactOrd (p : SkewPolynomial R) (s : ℕ) : Prop := OrdLT p (s + 1) ∧ p.coeff s ≠ 0

lemma OrdLT.mono {p : SkewPolynomial R} {m n : ℕ} (h : OrdLT p m) (hmn : m ≤ n) : OrdLT p n :=
  fun i hi => h i (le_trans hmn hi)

lemma ordLT_zero_left (m : ℕ) : OrdLT (0 : SkewPolynomial R) m := fun _ _ => rfl

lemma OrdLT.add {p q : SkewPolynomial R} {m : ℕ} (hp : OrdLT p m) (hq : OrdLT q m) : OrdLT (p + q) m :=
  fun i hi => by rw [SkewPolynomial.coeff_add, hp i hi, hq i hi, add_zero]

lemma ordLT_monomial {n m : ℕ} (hn : n < m) (a : R) : OrdLT (monomial n a) m :=
  fun i hi => by rw [coeff_monomial, if_neg (by omega)]

lemma eq_zero_of_ordLT_zero {p : SkewPolynomial R} (h : OrdLT p 0) : p = 0 :=
  SkewPolynomial.ext_iff.2 fun n => by simpa using h n (Nat.zero_le n)

lemma exists_ordLT (p : SkewPolynomial R) : ∃ n, OrdLT p n := by
  refine ⟨p.support.sup id + 1, fun i hi => ?_⟩
  by_contra h
  have hmem : i ∈ p.support := (SkewPolynomial.mem_support_iff).2 h
  have := Finset.le_sup (f := id) hmem
  simp at this; omega

/-- `OrdLT p (s + 1)` and `OrdLT p s` fails exactly when `s` is the order. -/
lemma OrdLT.exactOrd {p : SkewPolynomial R} {s : ℕ} (h : OrdLT p (s + 1)) (h' : ¬ OrdLT p s) :
    ExactOrd p s := by
  refine ⟨h, fun hs => h' fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · exact hs
  · exact h i hlt

lemma ExactOrd.ne_zero {p : SkewPolynomial R} {s : ℕ} (h : ExactOrd p s) : p ≠ 0 := by
  rintro rfl; exact h.2 rfl

/-- If `OrdLT p m` then `p` has no coefficient at an index `≥ m`; so an order `s` has `s < m`. -/
lemma ExactOrd.lt_of_ordLT {p : SkewPolynomial R} {s m : ℕ} (h : ExactOrd p s) (hm : OrdLT p m) : s < m := by
  by_contra hle; exact h.2 (hm s (by omega))

/-- The order is unique. -/
lemma ExactOrd.unique {p : SkewPolynomial R} {s t : ℕ} (hs : ExactOrd p s) (ht : ExactOrd p t) : s = t := by
  have := hs.lt_of_ordLT ht.1; have := ht.lt_of_ordLT hs.1; omega

/-- A nonzero skew polynomial has an order. -/
lemma exists_exactOrd {p : SkewPolynomial R} (hp : p ≠ 0) : ∃ s, ExactOrd p s := by
  classical
  have hex : ∃ n, OrdLT p n := exists_ordLT p
  have h0 : Nat.find hex ≠ 0 := fun h => hp (eq_zero_of_ordLT_zero (h ▸ Nat.find_spec hex))
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨s, (hs ▸ Nat.find_spec hex).exactOrd fun h => ?_⟩
  have := Nat.find_min' hex h
  omega

end Order

section OrderRing

variable {R : Type*} [Ring R]

lemma OrdLT.neg {p : SkewPolynomial R} {m : ℕ} (hp : OrdLT p m) : OrdLT (-p) m :=
  fun i hi => by rw [SkewPolynomial.coeff_neg, hp i hi, neg_zero]

lemma OrdLT.sub {p q : SkewPolynomial R} {m : ℕ} (hp : OrdLT p m) (hq : OrdLT q m) : OrdLT (p - q) m :=
  fun i hi => by rw [SkewPolynomial.coeff_sub, hp i hi, hq i hi, sub_zero]

end OrderRing

/-! ## Coefficients of a product -/

section Mul

variable {R : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- Coefficients of `c E^k * p`. -/
lemma coeff_monomial_mul (k : ℕ) (c : R) (p : SkewPolynomial R) (j : ℕ) :
    (monomial k c * p).coeff j = if k ≤ j then c * (ofAdd k • p.coeff (j - k)) else 0 := by
  induction p using SkewPolynomial.induction generalizing j with
  | h0 => simp
  | ha n r q _ _ ih =>
    rw [mul_add, SkewPolynomial.coeff_add, ih, monomial_mul_monomial, coeff_monomial,
      SkewPolynomial.coeff_add, coeff_monomial, φ_iterate_apply]
    by_cases hk : k ≤ j
    · rw [if_pos hk, if_pos hk, smul_add, mul_add]
      by_cases hn : k + n = j
      · rw [if_pos hn, if_pos (by omega)]
      · rw [if_neg hn, if_neg (by omega), smul_zero, mul_zero]
    · rw [if_neg hk, if_neg hk, if_neg (by omega), add_zero]

/-- **Coefficients of a product.** -/
theorem coeff_mul (p q : SkewPolynomial R) (j : ℕ) :
    (p * q).coeff j = ∑ i ∈ Finset.range (j + 1), p.coeff i * (ofAdd i • q.coeff (j - i)) := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha n r p _ _ ih =>
    rw [add_mul, SkewPolynomial.coeff_add, ih, coeff_monomial_mul]
    simp only [SkewPolynomial.coeff_add, add_mul, Finset.sum_add_distrib, coeff_monomial, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_add_one_iff]

/-- Orders add at most: `ord (p * q) ≤ ord p + ord q`. -/
theorem OrdLT.mul {p q : SkewPolynomial R} {m n : ℕ} (hp : OrdLT p (m + 1)) (hq : OrdLT q (n + 1)) :
    OrdLT (p * q) (m + n + 1) := by
  intro j hj
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : m + 1 ≤ i
  · rw [hp i hi, zero_mul]
  · rw [hq (j - i) (by omega), smul_zero, mul_zero]

/-- **Top coefficient of a product.** -/
theorem coeff_mul_top {p q : SkewPolynomial R} {m n : ℕ} (hp : OrdLT p (m + 1)) (hq : OrdLT q (n + 1)) :
    (p * q).coeff (m + n) = p.coeff m * (ofAdd m • q.coeff n) := by
  rw [coeff_mul, Finset.sum_eq_single m]
  · rw [Nat.add_sub_cancel_left]
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · rw [hq (m + n - i) (by omega), smul_zero, mul_zero]
    · rw [hp i (by omega), zero_mul]
  · intro h; simp at h

/-- **Bottom coefficient of a product.** -/
theorem coeff_mul_zero (p q : SkewPolynomial R) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_mul]

end Mul

/-! ## Over a division ring: right division, orders add -/

section DivisionRing

variable {F : Type*} [DivisionRing F] [MulSemiringAction (Multiplicative ℕ) F]

/-- The twist is injective: every ring hom out of a division ring is. -/
lemma smul_ne_zero' (k : ℕ) {b : F} (hb : b ≠ 0) : (ofAdd k • b : F) ≠ 0 := by
  intro h
  apply hb
  have hinj := (MulSemiringAction.toRingHom (Multiplicative ℕ) F (ofAdd k)).injective
  exact hinj (by simpa using h)

/-- **Right division.**  If `B` has order exactly `m`, every `A` is `Q * B + R` with `ord R < m`.  Only the
injectivity of the twist is used. -/
theorem exists_rightDiv (B : SkewPolynomial F) (m : ℕ) (hB : ExactOrd B m) (A : SkewPolynomial F) :
    ∃ Q R : SkewPolynomial F, A = Q * B + R ∧ OrdLT R m := by
  obtain ⟨hB, hb⟩ := hB
  obtain ⟨n, hn⟩ := exists_ordLT A
  induction n generalizing A with
  | zero => exact ⟨0, A, by simp, hn.mono (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases hnm : n + 1 ≤ m
    · exact ⟨0, A, by simp, hn.mono hnm⟩
    · set k := n - m with hk
      set c : F := A.coeff n * (ofAdd k • B.coeff m)⁻¹
      have hA' : OrdLT (A - monomial k c * B) n := by
        intro i hi
        rw [SkewPolynomial.coeff_sub, coeff_monomial_mul, if_pos (by omega)]
        rcases Nat.eq_or_lt_of_le hi with h | h
        · have : i - k = m := by omega
          rw [this, ← h, mul_assoc, inv_mul_cancel₀ (smul_ne_zero' k hb), mul_one, sub_self]
        · rw [hn i (by omega), hB (i - k) (by omega), smul_zero, mul_zero, sub_zero]
      obtain ⟨Q, R, hQR, hR⟩ := ih (A - monomial k c * B) hA'
      exact ⟨Q + monomial k c, R, by rw [add_mul, add_right_comm, ← hQR, sub_add_cancel], hR⟩

/-- **Orders add** over a division ring. -/
theorem ExactOrd.mul {p q : SkewPolynomial F} {m n : ℕ} (hp : ExactOrd p m) (hq : ExactOrd q n) :
    ExactOrd (p * q) (m + n) :=
  ⟨hp.1.mul hq.1, by rw [coeff_mul_top hp.1 hq.1]; exact mul_ne_zero hp.2 (smul_ne_zero' m hq.2)⟩

/-- `F[E; φ]` has no zero divisors. -/
theorem mul_ne_zero' {p q : SkewPolynomial F} (hp : p ≠ 0) (hq : q ≠ 0) : p * q ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_exactOrd hp
  obtain ⟨n, hn⟩ := exists_exactOrd hq
  exact (hm.mul hn).ne_zero

instance : NoZeroDivisors (SkewPolynomial F) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} h := by
    by_contra hpq
    push Not at hpq
    exact mul_ne_zero' hpq.1 hpq.2 h

/-- In a factorisation `P = Y * G`, the order of `G` is at most that of `P`, and the cofactor has the difference. -/
theorem ExactOrd.of_mul {Y G : SkewPolynomial F} {r s : ℕ} (hP : ExactOrd (Y * G) r) (hG : ExactOrd G s) :
    s ≤ r ∧ ExactOrd Y (r - s) := by
  have hY : Y ≠ 0 := by rintro rfl; exact hP.ne_zero (zero_mul G)
  obtain ⟨t, ht⟩ := exists_exactOrd hY
  have := (ht.mul hG).unique hP
  exact ⟨by omega, by rwa [show r - s = t by omega]⟩

end DivisionRing

/-! ## Coefficientwise maps along an equivariant ring hom -/

section Map

variable {R S : Type*} [Semiring R] [MulSemiringAction (Multiplicative ℕ) R]
  [Semiring S] [MulSemiringAction (Multiplicative ℕ) S]

/-- Equivariance for `ofAdd 1` gives equivariance for every `ofAdd n`. -/
lemma map_ofAdd_smul (f : R →+* S) (hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a) (n : ℕ) (a : R) :
    f (ofAdd n • a) = ofAdd n • f a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [show (ofAdd (n + 1) : Multiplicative ℕ) = ofAdd 1 * ofAdd n by rw [← ofAdd_add, add_comm],
      mul_smul, mul_smul, hf, ih]

/-- The coefficientwise image of `p` under `f` (no compatibility needed to define it). -/
noncomputable def mapCoeffs (f : R →+* S) (p : SkewPolynomial R) : SkewPolynomial S :=
  ⟨Finsupp.mapRange f f.map_zero (SkewMonoidAlgebra.coeff p)⟩

omit [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S] in
@[simp] lemma coeff_mapCoeffs (f : R →+* S) (p : SkewPolynomial R) (n : ℕ) :
    (mapCoeffs f p).coeff n = f (p.coeff n) := rfl

/-- **The coefficientwise map** `R[E; φ] →+* S[E; φ]` along a ring hom commuting with the twist. -/
noncomputable def mapRingHom (f : R →+* S) (hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a) :
    SkewPolynomial R →+* SkewPolynomial S where
  toFun := mapCoeffs f
  map_one' := SkewPolynomial.ext fun n => by
    rw [coeff_mapCoeffs, coeff_one, coeff_one]; split_ifs <;> simp
  map_mul' p q := SkewPolynomial.ext fun j => by
    rw [coeff_mapCoeffs, coeff_mul, coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_ofAdd_smul f hf, coeff_mapCoeffs, coeff_mapCoeffs]
  map_zero' := SkewPolynomial.ext fun n => by simp
  map_add' p q := SkewPolynomial.ext fun n => by simp

@[simp] lemma coeff_mapRingHom (f : R →+* S) (hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a)
    (p : SkewPolynomial R) (n : ℕ) : (mapRingHom f hf p).coeff n = f (p.coeff n) := rfl

lemma mapRingHom_monomial (f : R →+* S) (hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a) (n : ℕ) (a : R) :
    mapRingHom f hf (monomial n a) = monomial n (f a) :=
  SkewPolynomial.ext fun i => by
    rw [coeff_mapRingHom, coeff_monomial, coeff_monomial]; split_ifs <;> simp

lemma mapRingHom_C (f : R →+* S) (hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a) (a : R) :
    mapRingHom f hf (SkewPolynomial.C a) = SkewPolynomial.C (f a) :=
  mapRingHom_monomial f hf 0 a

lemma OrdLT.map {p : SkewPolynomial R} {m : ℕ} (h : OrdLT p m) (f : R →+* S)
    (hf : ∀ a, f (ofAdd 1 • a) = ofAdd 1 • f a) : OrdLT (mapRingHom f hf p) m :=
  fun i hi => by rw [coeff_mapRingHom, h i hi, map_zero]

end Map

/-! ## The trivial action: skew polynomials are polynomials -/

section Trivial

variable {R : Type*} [Semiring R]

/-- The skew polynomial with the same coefficients, read as an ordinary polynomial. -/
noncomputable def toPoly (p : SkewPolynomial R) : Polynomial R :=
  Polynomial.ofFinsupp
    (AddMonoidAlgebra.ofCoeff (Finsupp.equivMapDomain Multiplicative.toAdd (SkewMonoidAlgebra.coeff p)))

/-- The ordinary polynomial with the same coefficients, read as a skew polynomial. -/
noncomputable def ofPoly (p : Polynomial R) : SkewPolynomial R :=
  ⟨Finsupp.equivMapDomain Multiplicative.ofAdd p.toFinsupp.coeff⟩

@[simp] lemma coeff_toPoly (p : SkewPolynomial R) (n : ℕ) : (toPoly p).coeff n = p.coeff n := by
  simp [toPoly, SkewPolynomial.coeff, Finsupp.equivMapDomain_apply]

@[simp] lemma coeff_ofPoly (p : Polynomial R) (n : ℕ) : (ofPoly p).coeff n = p.coeff n := by
  simp [ofPoly, SkewPolynomial.coeff, Finsupp.equivMapDomain_apply, Polynomial.coeff]

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- **Trivial action.**  If the monoid acts trivially, `R[E; id] ≃+* R[X]`, `E ↦ X`, coefficients kept. -/
noncomputable def trivialEquiv (htriv : ∀ (g : Multiplicative ℕ) (a : R), g • a = a) :
    SkewPolynomial R ≃+* Polynomial R where
  toFun := toPoly
  invFun := ofPoly
  left_inv p := SkewPolynomial.ext fun n => by simp
  right_inv p := Polynomial.ext fun n => by simp
  map_mul' p q := Polynomial.ext fun j => by
    rw [coeff_toPoly, coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (toPoly p).coeff a * (toPoly q).coeff b)]
    simp [htriv]
  map_add' p q := Polynomial.ext fun n => by simp

@[simp] lemma coeff_trivialEquiv (htriv : ∀ (g : Multiplicative ℕ) (a : R), g • a = a)
    (p : SkewPolynomial R) (n : ℕ) : (trivialEquiv htriv p).coeff n = p.coeff n :=
  coeff_toPoly p n

lemma trivialEquiv_monomial (htriv : ∀ (g : Multiplicative ℕ) (a : R), g • a = a) (n : ℕ) (a : R) :
    trivialEquiv htriv (monomial n a) = Polynomial.monomial n a :=
  Polynomial.ext fun i => by
    rw [coeff_trivialEquiv, coeff_monomial, Polynomial.coeff_monomial]

end Trivial

end JonesRec.Ore
