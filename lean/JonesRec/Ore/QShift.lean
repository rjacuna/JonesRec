import JonesRec.Ore.Skew

/-!
# The q-shift on `K(x)` and the q-Weyl algebra `K(x)[E; x ↦ q x]`

For a field `K` and `q ∈ K`, `qShiftEquiv K q` is the automorphism `c(x) ↦ c(q x)` of `K(x) = RatFunc K` when
`q ≠ 0` (the inverse is `x ↦ q⁻¹ x`).  It is built on `K[x]` by `Polynomial.algEquivOfCompEqX` and extended to the
fraction field by `IsFractionRing.ringEquivOfRingEquiv`.  At `q = 0` it is the identity, a junk value that keeps the
definition total, so that the operator rings below depend on `q` alone; every statement about the shift itself
assumes `q ≠ 0`.

A `SkewPolynomial` reads its twist from an instance, so the twist has to be visible in the coefficient type.
`QRat K q` is a type synonym of `RatFunc K` carrying the action `ofAdd n • c = c(qⁿ x)`, and
`QRat.ofRat : RatFunc K ≃+* QRat K q` is the identity.  The q-Weyl algebra is `QWeyl K q = SkewPolynomial (QRat K q)`,
where `E * c(x) = c(q x) * E`.  Right division (`exists_rightDiv`) and (M2) (`JonesRec/Ore/Ann.lean`) apply to it
as to any skew polynomial ring over a field.

* `qShift_bijective`, `qShift_X` (`x ↦ q x`), `qShift_C` (constants are fixed), `qShift_algebraMap`
  (`p ↦ p(q x)` on polynomials).
* `QRat.smul_ofRat`: `ofAdd n • ofRat c = ofRat (qShiftⁿ c)`; `QRat.smul_X`: `ofAdd n • x = qⁿ x`;
  `QRat.smul_algebraMap`: constants are fixed.
* The two instances used downstream: `Dq = QWeyl (RatFunc ℚ) X`, the operator ring over `ℚ(q)(x)` with `q` the
  variable of `ℚ(q)`, and `Dg g = QWeyl ℚ g`, the operator ring over `ℚ(x)` with `x ↦ g x`.  In both, `q` is not a
  root of unity (`qX_pow_ne_one`, `g_pow_ne_one` for `g ∉ {0, 1, -1}`).
-/

namespace JonesRec.Ore

open Multiplicative

variable (K : Type*) [Field K]

/-! ## The shift on `K[x]` and `K(x)` -/

section Shift

open Polynomial in
/-- `p(x) ↦ p(q x)` on `K[x]`, an automorphism since `q ≠ 0`. -/
noncomputable def polyShift (q : K) (hq : q ≠ 0) : K[X] ≃+* K[X] :=
  (algEquivOfCompEqX (Polynomial.C q * Polynomial.X) (Polynomial.C q⁻¹ * Polynomial.X)
    (by simp [Polynomial.mul_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hq])
    (by simp [Polynomial.mul_comp, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hq])).toRingEquiv

open Polynomial in
lemma polyShift_apply (q : K) (hq : q ≠ 0) (p : K[X]) :
    polyShift K q hq p = p.comp (Polynomial.C q * Polynomial.X) := by
  simp [polyShift, algEquivOfCompEqX, Polynomial.comp_eq_aeval]

open Classical in
/-- `c(x) ↦ c(q x)` on `K(x)` (the identity at the junk value `q = 0`). -/
noncomputable def qShiftEquiv (q : K) : RatFunc K ≃+* RatFunc K :=
  if hq : q = 0 then RingEquiv.refl _ else IsFractionRing.ringEquivOfRingEquiv (polyShift K q hq)

/-- `c(x) ↦ c(q x)` on `K(x)`, as a ring hom. -/
noncomputable def qShift (q : K) : RatFunc K →+* RatFunc K := (qShiftEquiv K q).toRingHom

variable {K}

@[simp] lemma qShiftEquiv_apply (q : K) (c : RatFunc K) : qShiftEquiv K q c = qShift K q c := rfl

/-- The shift is bijective (for `q ≠ 0` it is `x ↦ q x`, with inverse `x ↦ q⁻¹ x`). -/
theorem qShift_bijective (q : K) : Function.Bijective (qShift K q) := (qShiftEquiv K q).bijective

open Polynomial in
/-- On polynomials the shift is `p ↦ p(q x)`. -/
theorem qShift_algebraMap {q : K} (hq : q ≠ 0) (p : K[X]) :
    qShift K q (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (Polynomial.C q * Polynomial.X)) := by
  rw [← polyShift_apply K q hq]
  simp only [qShift, qShiftEquiv, dif_neg hq, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := RatFunc K) (L := RatFunc K)
    (polyShift K q hq) p

/-- `x ↦ q x`. -/
theorem qShift_X {q : K} (hq : q ≠ 0) : qShift K q RatFunc.X = RatFunc.C q * RatFunc.X := by
  have h := qShift_algebraMap hq Polynomial.X
  rw [Polynomial.X_comp, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at h
  exact h

/-- Constants are fixed. -/
theorem qShift_C (q : K) (a : K) : qShift K q (RatFunc.C a) = RatFunc.C a := by
  by_cases hq : q = 0
  · simp [qShift, qShiftEquiv, hq]
  · have h := qShift_algebraMap hq (Polynomial.C a)
    rwa [Polynomial.C_comp, RatFunc.algebraMap_C] at h

end Shift

/-! ## `K(x)` with the q-shift action, and the q-Weyl algebra -/

set_option linter.unusedVariables false in
/-- `K(x)` carrying the action `ofAdd n • c = c(qⁿ x)`: a type synonym of `RatFunc K`. -/
def QRat (q : K) : Type _ := RatFunc K

namespace QRat

variable {K} (q : K)

noncomputable instance : Field (QRat K q) := inferInstanceAs (Field (RatFunc K))

noncomputable instance : Algebra K (QRat K q) := inferInstanceAs (Algebra K (RatFunc K))

/-- The identification `RatFunc K ≃+* QRat K q`. -/
noncomputable def ofRat : RatFunc K ≃+* QRat K q := RingEquiv.refl _

/-- The q-shift as an automorphism of `QRat K q`. -/
noncomputable def shiftAut : RingAut (QRat K q) :=
  ((ofRat q).symm.trans (qShiftEquiv K q)).trans (ofRat q)

/-- The action `ofAdd n • c = c(qⁿ x)`. -/
noncomputable instance : MulSemiringAction (Multiplicative ℕ) (QRat K q) :=
  MulSemiringAction.compHom _ (powersHom (RingAut (QRat K q)) (shiftAut q))

variable {q}

lemma smul_def (n : ℕ) (c : QRat K q) : (ofAdd n • c : QRat K q) = (shiftAut q ^ n) c := rfl

/-- `ofAdd 1` acts by the q-shift. -/
theorem smul_one_ofRat (c : RatFunc K) : (ofAdd 1 • ofRat q c : QRat K q) = ofRat q (qShift K q c) := by
  rw [smul_def, pow_one]; rfl

/-- `ofAdd n` acts by the `n`-th iterate of the q-shift. -/
theorem smul_ofRat (n : ℕ) (c : RatFunc K) :
    (ofAdd n • ofRat q c : QRat K q) = ofRat q ((qShift K q)^[n] c) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [show (ofAdd (n + 1) : Multiplicative ℕ) = ofAdd 1 * ofAdd n by rw [← ofAdd_add, add_comm],
      mul_smul, ih, smul_one_ofRat, Function.iterate_succ_apply']

lemma algebraMap_eq (a : K) : algebraMap K (QRat K q) a = ofRat q (RatFunc.C a) := rfl

/-- Constants are fixed by the action. -/
theorem smul_algebraMap (n : ℕ) (a : K) : (ofAdd n • algebraMap K (QRat K q) a : QRat K q) =
    algebraMap K (QRat K q) a := by
  rw [algebraMap_eq, smul_ofRat]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, qShift_C]

/-- `ofAdd n • x = qⁿ x`. -/
theorem smul_X (hq : q ≠ 0) (n : ℕ) :
    (ofAdd n • ofRat q RatFunc.X : QRat K q) = ofRat q (RatFunc.C (q ^ n) * RatFunc.X) := by
  rw [smul_ofRat]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, qShift_C, qShift_X hq, ← mul_assoc, ← map_mul, pow_succ]

end QRat

/-- **The q-Weyl algebra** `K(x)[E; σ]` with `σ(x) = q x`, i.e. `E * c(x) = c(q x) * E`. -/
abbrev QWeyl (q : K) := SkewPolynomial (QRat K q)

/-- The commutation rule `E * x = q x * E`. -/
theorem QWeyl.E_mul_X {q : K} (hq : q ≠ 0) :
    (SkewPolynomial.monomial 1 1 : QWeyl K q) * SkewPolynomial.C (QRat.ofRat q RatFunc.X) =
      SkewPolynomial.C (QRat.ofRat q (RatFunc.C q * RatFunc.X)) * SkewPolynomial.monomial 1 1 := by
  rw [SkewPolynomial.monomial_mul_C, SkewPolynomial.C_mul_monomial, Function.iterate_one,
    SkewPolynomial.φ_def, MulSemiringAction.toRingHom_apply, QRat.smul_X hq, pow_one, one_mul, mul_one]

/-! ## The two instances -/

/-- The operator ring over `ℚ(q)(x)`, with `q` the variable of `ℚ(q) = RatFunc ℚ`. -/
abbrev Dq := QWeyl (RatFunc ℚ) RatFunc.X

/-- The operator ring over `ℚ(x)` with `x ↦ g x`, for `g ∈ ℚ`. -/
abbrev Dg (g : ℚ) := QWeyl ℚ g

lemma qX_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero

/-- `q` is not a root of unity in `ℚ(q)`. -/
theorem qX_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
  have h' := congrArg Polynomial.natDegree (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) h)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h'
  exact hn h'

/-- `g ∈ ℚ` with `g ∉ {0, 1, -1}` is not a root of unity. -/
theorem g_pow_ne_one {g : ℚ} (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {n : ℕ} (hn : n ≠ 0) : g ^ n ≠ 1 := by
  rw [Ne, pow_eq_one_iff_cases]
  rintro (h | h | ⟨h, _⟩)
  exacts [hn h, hg.2.1 h, hg.2.2 h]

end JonesRec.Ore
