import JonesRec.Ore.QShiftPow
import JonesRec.Ore.DCurv

/-!
# The system route: local data of a rational function at `0` and at `∞` (S8, part 1)

For `c ∈ QRat K q` (`= K(x)` with the shift `σ c = c(q x)`):

* `ord0 c : ℤ` (the `x`-adic order) and `lead0 c : K` (the leading coefficient at `0`):
  `c = lead0 c · x^{ord0 c} · (1 + O(x))`;
* `degInf c : ℤ` (`= RatFunc.intDegree`) and `leadInf c : K`: `c = leadInf c · x^{degInf c} · (1 + O(1/x))`.

All four are read off any representation `c = p / r` with `p, r ∈ K[x]` nonzero (`ord0_eq`, `lead0_eq`, `degInf_eq`,
`leadInf_eq`), so they are multiplicative (`*_mul`, `*_inv`, `*_div`) and satisfy, for `q ≠ 0`,
`ord0 (σ c) = ord0 c`, `lead0 (σ c) = q^{ord0 c} lead0 c`, `degInf (σ c) = degInf c`,
`leadInf (σ c) = q^{degInf c} leadInf c` (`*_σF`).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `toRat`, `ord0`, `lead0`, `degInf`, `leadInf`, `xQ` (`= ιQ q X`), and their values on `ιQ q p`, on constants and on
  `xQ ^ m` (`ord0_ιQ`, …, `leadInf_xQ_zpow`).
* `ord0_mul`, `lead0_mul`, `degInf_mul`, `leadInf_mul` and the `_inv`, `_div` forms.
* `ord0_σF`, `lead0_σF`, `degInf_σF`, `leadInf_σF` (the shift).
* **`eq_ιQ_of_ord0_nonneg`**: a function with no pole at a finite nonzero point (`x^N c` a polynomial) and
  `ord0 c ≥ 0` is a polynomial, of degree `degInf c`.
* The polynomial scaling lemmas `natDegree_comp_C_mul_X`, `natTrailingDegree_comp_C_mul_X`,
  `leadingCoeff_comp_C_mul_X`, `trailingCoeff_comp_C_mul_X` (root names in this namespace; `Sys/Edge.lean`'s
  versions are `protected`).

Landed from the L7 pilot S8 (`S8Local.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open Polynomial Multiplicative JonesRec.Ore

variable {K : Type*} [Field K] {q : K}

/-! ## Polynomials: scaling `p(x) ↦ p(q x)` -/

section Scale

lemma natTrailingDegree_comp_C_mul_X {q : K} (hq : q ≠ 0) (p : K[X]) :
    (p.comp (C q * X)).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · simp [hp]
  have hc : ∀ n, (p.comp (C q * X)).coeff n = 0 ↔ p.coeff n = 0 := fun n => by
    rw [comp_C_mul_X_coeff, mul_eq_zero, or_iff_left (pow_ne_zero _ hq)]
  have hp' : p.comp (C q * X) ≠ 0 := fun h => hp (by
    ext n; have := (hc n).1 (by rw [h, coeff_zero]); rw [this, coeff_zero])
  apply le_antisymm
  · exact natTrailingDegree_le_of_ne_zero (fun h => (trailingCoeff_nonzero_iff_nonzero.2 hp) ((hc _).1 h))
  · refine le_natTrailingDegree hp' fun m hm => (hc m).2 (coeff_eq_zero_of_lt_natTrailingDegree hm)

lemma trailingCoeff_comp_C_mul_X {q : K} (hq : q ≠ 0) (p : K[X]) :
    (p.comp (C q * X)).trailingCoeff = p.trailingCoeff * q ^ p.natTrailingDegree := by
  rw [trailingCoeff, natTrailingDegree_comp_C_mul_X hq, comp_C_mul_X_coeff]; rfl

lemma natDegree_comp_C_mul_X {q : K} (hq : q ≠ 0) (p : K[X]) :
    (p.comp (C q * X)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X q hq, mul_one]

lemma leadingCoeff_comp_C_mul_X {q : K} (hq : q ≠ 0) (p : K[X]) :
    (p.comp (C q * X)).leadingCoeff = p.leadingCoeff * q ^ p.natDegree := by
  rw [leadingCoeff, natDegree_comp_C_mul_X hq, comp_C_mul_X_coeff]; rfl

lemma comp_C_mul_X_ne_zero {q : K} (hq : q ≠ 0) {p : K[X]} (hp : p ≠ 0) : p.comp (C q * X) ≠ 0 := by
  rw [Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hq)]; exact hp

end Scale

/-! ## The four local invariants -/

/-- The function itself, as an element of `RatFunc K`. -/
noncomputable abbrev toRat (c : QRat K q) : RatFunc K := (QRat.ofRat q).symm c

/-- The order at `0`. -/
noncomputable def ord0 (c : QRat K q) : ℤ :=
  ((toRat c).num.natTrailingDegree : ℤ) - (toRat c).denom.natTrailingDegree

/-- The leading coefficient at `0`. -/
noncomputable def lead0 (c : QRat K q) : K := (toRat c).num.trailingCoeff / (toRat c).denom.trailingCoeff

/-- The degree at `∞` (`RatFunc.intDegree`). -/
noncomputable def degInf (c : QRat K q) : ℤ := (toRat c).intDegree

/-- The leading coefficient at `∞`. -/
noncomputable def leadInf (c : QRat K q) : K := (toRat c).num.leadingCoeff / (toRat c).denom.leadingCoeff

lemma ιQ_div_eq (p r : K[X]) :
    ιQ q p / ιQ q r = QRat.ofRat q (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) r) := by
  rw [ιQ_apply, ιQ_apply, map_div₀]

/-- The representation `c = num / denom`. -/
lemma eq_ιQ_num_div_denom (c : QRat K q) : c = ιQ q (toRat c).num / ιQ q (toRat c).denom := by
  rw [ιQ_div_eq, RatFunc.num_div_denom]; rfl

lemma toRat_ne_zero {c : QRat K q} (hc : c ≠ 0) : toRat c ≠ 0 := by
  simpa using hc

/-- The cross-multiplication identity behind every `*_eq` lemma. -/
lemma num_mul_eq {c : QRat K q} {p r : K[X]} (hr : r ≠ 0) (h : c = ιQ q p / ιQ q r) :
    (toRat c).num * r = p * (toRat c).denom := by
  rw [RatFunc.num_mul_eq_mul_denom_iff hr]
  rw [h, ιQ_div_eq]; rfl

theorem ord0_eq {c : QRat K q} {p r : K[X]} (hp : p ≠ 0) (hr : r ≠ 0) (h : c = ιQ q p / ιQ q r) :
    ord0 c = (p.natTrailingDegree : ℤ) - r.natTrailingDegree := by
  have hc : c ≠ 0 := by rw [h]; exact div_ne_zero (ιQ_ne_zero hp) (ιQ_ne_zero hr)
  have e := congrArg natTrailingDegree (num_mul_eq hr h)
  rw [natTrailingDegree_mul (RatFunc.num_ne_zero (toRat_ne_zero hc)) hr,
    natTrailingDegree_mul hp (RatFunc.denom_ne_zero _)] at e
  unfold ord0; omega

theorem lead0_eq {c : QRat K q} {p r : K[X]} (hr : r ≠ 0) (h : c = ιQ q p / ιQ q r) :
    lead0 c = p.trailingCoeff / r.trailingCoeff := by
  have e := congrArg trailingCoeff (num_mul_eq hr h)
  rw [trailingCoeff_mul, trailingCoeff_mul] at e
  unfold lead0
  rw [div_eq_div_iff (trailingCoeff_nonzero_iff_nonzero.2 (RatFunc.denom_ne_zero _))
    (trailingCoeff_nonzero_iff_nonzero.2 hr), e]

theorem degInf_eq {c : QRat K q} {p r : K[X]} (hp : p ≠ 0) (hr : r ≠ 0) (h : c = ιQ q p / ιQ q r) :
    degInf c = (p.natDegree : ℤ) - r.natDegree := by
  have hc : c ≠ 0 := by rw [h]; exact div_ne_zero (ιQ_ne_zero hp) (ιQ_ne_zero hr)
  have e := congrArg natDegree (num_mul_eq hr h)
  rw [natDegree_mul (RatFunc.num_ne_zero (toRat_ne_zero hc)) hr,
    natDegree_mul hp (RatFunc.denom_ne_zero _)] at e
  unfold degInf RatFunc.intDegree; omega

theorem leadInf_eq {c : QRat K q} {p r : K[X]} (hr : r ≠ 0) (h : c = ιQ q p / ιQ q r) :
    leadInf c = p.leadingCoeff / r.leadingCoeff := by
  have e := congrArg leadingCoeff (num_mul_eq hr h)
  rw [leadingCoeff_mul, leadingCoeff_mul] at e
  unfold leadInf
  rw [div_eq_div_iff (leadingCoeff_ne_zero.2 (RatFunc.denom_ne_zero _)) (leadingCoeff_ne_zero.2 hr), e]

/-- Every nonzero `c` has a representation `ιQ p / ιQ r` with `p, r ≠ 0`. -/
lemma exists_rep {c : QRat K q} (hc : c ≠ 0) :
    ∃ p r : K[X], p ≠ 0 ∧ r ≠ 0 ∧ c = ιQ q p / ιQ q r :=
  ⟨_, _, RatFunc.num_ne_zero (toRat_ne_zero hc), RatFunc.denom_ne_zero _, eq_ιQ_num_div_denom c⟩

/-! ### Multiplicativity -/

lemma rep_mul {c d : QRat K q} {p r p' r' : K[X]} (h : c = ιQ q p / ιQ q r)
    (h' : d = ιQ q p' / ιQ q r') : c * d = ιQ q (p * p') / ιQ q (r * r') := by
  rw [h, h', map_mul, map_mul, div_mul_div_comm]

theorem ord0_mul {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : ord0 (c * d) = ord0 c + ord0 d := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  obtain ⟨p', r', hp', hr', h'⟩ := exists_rep hd
  rw [ord0_eq (mul_ne_zero hp hp') (mul_ne_zero hr hr') (rep_mul h h'), ord0_eq hp hr h,
    ord0_eq hp' hr' h', natTrailingDegree_mul hp hp', natTrailingDegree_mul hr hr']
  push_cast; ring

theorem lead0_mul {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : lead0 (c * d) = lead0 c * lead0 d := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  obtain ⟨p', r', hp', hr', h'⟩ := exists_rep hd
  rw [lead0_eq (mul_ne_zero hr hr') (rep_mul h h'), lead0_eq hr h,
    lead0_eq hr' h', trailingCoeff_mul, trailingCoeff_mul, div_mul_div_comm]

theorem degInf_mul {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : degInf (c * d) = degInf c + degInf d := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  obtain ⟨p', r', hp', hr', h'⟩ := exists_rep hd
  rw [degInf_eq (mul_ne_zero hp hp') (mul_ne_zero hr hr') (rep_mul h h'), degInf_eq hp hr h,
    degInf_eq hp' hr' h', natDegree_mul hp hp', natDegree_mul hr hr']
  push_cast; ring

theorem leadInf_mul {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : leadInf (c * d) = leadInf c * leadInf d := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  obtain ⟨p', r', hp', hr', h'⟩ := exists_rep hd
  rw [leadInf_eq (mul_ne_zero hr hr') (rep_mul h h'), leadInf_eq hr h,
    leadInf_eq hr' h', leadingCoeff_mul, leadingCoeff_mul, div_mul_div_comm]

lemma rep_inv {c : QRat K q} {p r : K[X]} (h : c = ιQ q p / ιQ q r) : c⁻¹ = ιQ q r / ιQ q p := by
  rw [h, inv_div]

theorem ord0_inv {c : QRat K q} (hc : c ≠ 0) : ord0 c⁻¹ = -ord0 c := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [ord0_eq hr hp (rep_inv h), ord0_eq hp hr h]; ring

theorem lead0_inv {c : QRat K q} (hc : c ≠ 0) : lead0 c⁻¹ = (lead0 c)⁻¹ := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [lead0_eq hp (rep_inv h), lead0_eq hr h, inv_div]

theorem degInf_inv {c : QRat K q} (hc : c ≠ 0) : degInf c⁻¹ = -degInf c := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [degInf_eq hr hp (rep_inv h), degInf_eq hp hr h]; ring

theorem leadInf_inv {c : QRat K q} (hc : c ≠ 0) : leadInf c⁻¹ = (leadInf c)⁻¹ := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [leadInf_eq hp (rep_inv h), leadInf_eq hr h, inv_div]

theorem ord0_div {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : ord0 (c / d) = ord0 c - ord0 d := by
  rw [div_eq_mul_inv, ord0_mul hc (inv_ne_zero hd), ord0_inv hd]; ring

theorem lead0_div {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : lead0 (c / d) = lead0 c / lead0 d := by
  rw [div_eq_mul_inv, lead0_mul hc (inv_ne_zero hd), lead0_inv hd, div_eq_mul_inv]

theorem degInf_div {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : degInf (c / d) = degInf c - degInf d := by
  rw [div_eq_mul_inv, degInf_mul hc (inv_ne_zero hd), degInf_inv hd]; ring

theorem leadInf_div {c d : QRat K q} (hc : c ≠ 0) (hd : d ≠ 0) : leadInf (c / d) = leadInf c / leadInf d := by
  rw [div_eq_mul_inv, leadInf_mul hc (inv_ne_zero hd), leadInf_inv hd, div_eq_mul_inv]

/-! ### Polynomials, constants, `x` -/

lemma rep_ιQ (p : K[X]) : ιQ q p = ιQ q p / ιQ q 1 := by rw [map_one, div_one]

theorem ord0_ιQ {p : K[X]} (hp : p ≠ 0) : ord0 (ιQ q p) = p.natTrailingDegree := by
  rw [ord0_eq hp one_ne_zero (rep_ιQ p), natTrailingDegree_one]; simp

theorem lead0_ιQ (p : K[X]) : lead0 (ιQ q p) = p.trailingCoeff := by
  rw [lead0_eq one_ne_zero (rep_ιQ p)]
  simp [trailingCoeff]

theorem degInf_ιQ {p : K[X]} (hp : p ≠ 0) : degInf (ιQ q p) = p.natDegree := by
  rw [degInf_eq hp one_ne_zero (rep_ιQ p), natDegree_one]; simp

theorem leadInf_ιQ (p : K[X]) : leadInf (ιQ q p) = p.leadingCoeff := by
  rw [leadInf_eq one_ne_zero (rep_ιQ p), leadingCoeff_one, div_one]

lemma algebraMap_eq_ιQ (a : K) : algebraMap K (QRat K q) a = ιQ q (C a) := rfl

theorem ord0_const {a : K} (ha : a ≠ 0) : ord0 (algebraMap K (QRat K q) a) = 0 := by
  rw [algebraMap_eq_ιQ, ord0_ιQ (C_ne_zero.2 ha), natTrailingDegree_C]; rfl

theorem lead0_const (a : K) : lead0 (algebraMap K (QRat K q) a) = a := by
  rw [algebraMap_eq_ιQ, lead0_ιQ (C a)]; simp [trailingCoeff]

theorem degInf_const {a : K} (ha : a ≠ 0) : degInf (algebraMap K (QRat K q) a) = 0 := by
  rw [algebraMap_eq_ιQ, degInf_ιQ (C_ne_zero.2 ha), natDegree_C]; rfl

theorem leadInf_const (a : K) : leadInf (algebraMap K (QRat K q) a) = a := by
  rw [algebraMap_eq_ιQ, leadInf_ιQ (C a), leadingCoeff_C]

/-- `x` inside `QRat K q`. -/
noncomputable abbrev xQ : QRat K q := ιQ q X

lemma xQ_ne_zero : (xQ : QRat K q) ≠ 0 := ιQ_ne_zero X_ne_zero

theorem ord0_xQ_zpow (m : ℤ) : ord0 ((xQ : QRat K q) ^ m) = m := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, ← map_pow, ord0_ιQ (pow_ne_zero _ X_ne_zero), natTrailingDegree_X_pow]
  · rw [zpow_neg, zpow_natCast, ← map_pow, ord0_inv (ιQ_ne_zero (pow_ne_zero _ X_ne_zero)),
      ord0_ιQ (pow_ne_zero _ X_ne_zero), natTrailingDegree_X_pow]

theorem lead0_xQ_zpow (m : ℤ) : lead0 ((xQ : QRat K q) ^ m) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, ← map_pow, lead0_ιQ (X ^ k)]
    simp [trailingCoeff, natTrailingDegree_X_pow]
  · rw [zpow_neg, zpow_natCast, ← map_pow, lead0_inv (ιQ_ne_zero (pow_ne_zero _ X_ne_zero)),
      lead0_ιQ (X ^ k)]
    simp [trailingCoeff, natTrailingDegree_X_pow]

theorem degInf_xQ_zpow (m : ℤ) : degInf ((xQ : QRat K q) ^ m) = m := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, ← map_pow, degInf_ιQ (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
  · rw [zpow_neg, zpow_natCast, ← map_pow, degInf_inv (ιQ_ne_zero (pow_ne_zero _ X_ne_zero)),
      degInf_ιQ (pow_ne_zero _ X_ne_zero), natDegree_X_pow]

theorem leadInf_xQ_zpow (m : ℤ) : leadInf ((xQ : QRat K q) ^ m) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, ← map_pow, leadInf_ιQ (X ^ k), leadingCoeff_X_pow]
  · rw [zpow_neg, zpow_natCast, ← map_pow, leadInf_inv (ιQ_ne_zero (pow_ne_zero _ X_ne_zero)),
      leadInf_ιQ (X ^ k), leadingCoeff_X_pow, inv_one]

/-! ### The shift -/

open DCurv in
lemma σF_ιQ (hq : q ≠ 0) (p : K[X]) : σF (ιQ q p) = ιQ q (p.comp (C q * X)) := by
  show (ofAdd 1 • ιQ q p : QRat K q) = _
  rw [smul_ιQ hq, pow_one]

open DCurv in
lemma rep_σF (hq : q ≠ 0) {c : QRat K q} {p r : K[X]} (h : c = ιQ q p / ιQ q r) :
    σF c = ιQ q (p.comp (C q * X)) / ιQ q (r.comp (C q * X)) := by
  rw [h, map_div₀, σF_ιQ hq, σF_ιQ hq]

open DCurv in
lemma σF_ne_zero {c : QRat K q} (hc : c ≠ 0) : σF c ≠ 0 := (_root_.map_ne_zero _).2 hc

open DCurv in
theorem ord0_σF (hq : q ≠ 0) {c : QRat K q} (hc : c ≠ 0) : ord0 (σF c) = ord0 c := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [ord0_eq (comp_C_mul_X_ne_zero hq hp) (comp_C_mul_X_ne_zero hq hr) (rep_σF hq h), ord0_eq hp hr h,
    natTrailingDegree_comp_C_mul_X hq, natTrailingDegree_comp_C_mul_X hq]

open DCurv in
theorem lead0_σF (hq : q ≠ 0) {c : QRat K q} (hc : c ≠ 0) : lead0 (σF c) = q ^ ord0 c * lead0 c := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [lead0_eq (comp_C_mul_X_ne_zero hq hr) (rep_σF hq h), ord0_eq hp hr h,
    lead0_eq hr h, trailingCoeff_comp_C_mul_X hq, trailingCoeff_comp_C_mul_X hq, zpow_sub₀ hq,
    zpow_natCast, zpow_natCast]
  have h1 := pow_ne_zero r.natTrailingDegree hq
  field_simp

open DCurv in
theorem degInf_σF (hq : q ≠ 0) {c : QRat K q} (hc : c ≠ 0) : degInf (σF c) = degInf c := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [degInf_eq (comp_C_mul_X_ne_zero hq hp) (comp_C_mul_X_ne_zero hq hr) (rep_σF hq h), degInf_eq hp hr h,
    natDegree_comp_C_mul_X hq, natDegree_comp_C_mul_X hq]

open DCurv in
theorem leadInf_σF (hq : q ≠ 0) {c : QRat K q} (hc : c ≠ 0) : leadInf (σF c) = q ^ degInf c * leadInf c := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  rw [leadInf_eq (comp_C_mul_X_ne_zero hq hr) (rep_σF hq h), degInf_eq hp hr h,
    leadInf_eq hr h, leadingCoeff_comp_C_mul_X hq, leadingCoeff_comp_C_mul_X hq, zpow_sub₀ hq,
    zpow_natCast, zpow_natCast]
  have h1 := pow_ne_zero r.natDegree hq
  field_simp

/-! ### Polynomiality -/

/-- **A function with no pole at a finite nonzero point** (`x^N c` is a polynomial) and no pole at `0`
(`ord0 c ≥ 0`) is a polynomial, of degree `degInf c`. -/
theorem eq_ιQ_of_ord0_nonneg {c : QRat K q} (hc : c ≠ 0) {N : ℕ} {p : K[X]} (hN : xQ ^ N * c = ιQ q p)
    (h0 : 0 ≤ ord0 c) : ∃ p' : K[X], c = ιQ q p' ∧ (p'.natDegree : ℤ) = degInf c := by
  have hxN : (xQ : QRat K q) ^ N ≠ 0 := pow_ne_zero _ xQ_ne_zero
  have hp : p ≠ 0 := by
    rintro rfl; rw [map_zero] at hN; exact mul_ne_zero hxN hc hN
  have hrep : c = ιQ q p / ιQ q (X ^ N) := by
    rw [map_pow, ← hN, mul_div_cancel_left₀ _ hxN]
  have hord := ord0_eq hp (pow_ne_zero N X_ne_zero) hrep
  rw [natTrailingDegree_X_pow] at hord
  have hdvd : X ^ N ∣ p := X_pow_dvd_iff.2 fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  obtain ⟨p', rfl⟩ := hdvd
  have hc' : c = ιQ q p' := by
    rw [hrep, map_mul, mul_div_cancel_left₀ _ (ιQ_ne_zero (pow_ne_zero N X_ne_zero))]
  have hp' : p' ≠ 0 := by rintro rfl; rw [map_zero] at hc'; exact hc hc'
  exact ⟨p', hc', by rw [hc', degInf_ιQ hp']⟩

end JonesRec.Ore.Sys
