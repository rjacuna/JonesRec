import JonesRec.Holonomic.LaurentEnvelopeSupport
import JonesRec.Holonomic.ReciprocalProduct

/-! A Laurent lift of the actual reciprocal-product numerator. Laurent
exponents track the base parameter v; Q monomials live in the coefficient
ring. The proved band is independent of the selected trial shift. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open scoped LaurentPolynomial
open MvPolynomial
noncomputable section
variable {K α : Type*} [Field K] {r : ℕ}

abbrev BaseCoefficientRing (r : ℕ) := MvPolynomial (Fin r) ℤ

def baseMonomial (e : Fin r → ℕ) : BaseCoefficientRing r :=
  monomial (Finsupp.equivFunOnFinite.symm e) 1

def baseNumerator (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) : (BaseCoefficientRing r)[T;T⁻¹] :=
  ∏ t ∈ I, LaurentEnvelope.common
    (baseMonomial (fun j => ((a t).coeff j).toNat))
    (baseMonomial (fun j => (-(a t).coeff j).toNat))
    (a t).constant ((a t).shiftLower bound) ((a t).linear s) ((a t).shiftUpper bound)

/-- Actual base-v Laurent radius, computed from the affine presentation and
shift box. This is distinct from every coordinate's Q-degree. -/
def baseRadius (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) : ℤ :=
  ∑ t ∈ I, (((a t).shiftUpper bound-(a t).shiftLower bound).toNat : ℤ) *
    LaurentEnvelope.radiusBudget (a t).constant ((a t).shiftLower bound) ((a t).shiftUpper bound)

theorem baseNumerator_support (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    JonesRec.Recon.SupportedIn (baseNumerator I a bound s)
      (-baseRadius I a bound) (baseRadius I a bound) := by
  apply LaurentEnvelope.product_common_support
  · intro t _; exact ((a t).linear_box_bounds bound s hs).1
  · intro t _; exact ((a t).linear_box_bounds bound s hs).2

def baseUnit (v : K) (hv : v ≠ 0) : (MvPolynomial (Fin r) K)ˣ :=
  Units.map (C : K →+* MvPolynomial (Fin r) K).toMonoidHom (Units.mk0 v hv)

def baseSpecialize (v : K) (hv : v ≠ 0) :
    (BaseCoefficientRing r)[T;T⁻¹] →+* MvPolynomial (Fin r) K :=
  LaurentPolynomial.eval₂ (MvPolynomial.map (Int.castRingHom K)) (baseUnit v hv)

lemma baseUnit_zpow (v : K) (hv : v ≠ 0) (z : ℤ) :
    ((baseUnit (r := r) v hv)^z).val = C (v^z) := by
  simp [baseUnit, ← map_zpow, Units.val_zpow_eq_zpow_val]

lemma baseMonomial_map (e : Fin r → ℕ) :
    MvPolynomial.map (Int.castRingHom K) (baseMonomial e) =
      AffineMonomial.monomialOf (K := K) e := by
  simp [baseMonomial, AffineMonomial.monomialOf]

/-- The Laurent lift specializes exactly to the existing compiler numerator;
its base-parameter band therefore bounds the actual symbolic coefficients. -/
theorem baseNumerator_specialize (v : K) (hv : v ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (s : Index r) :
    baseSpecialize v hv (baseNumerator I a bound s) = numerator v I a bound s := by
  simp only [baseNumerator, numerator, map_prod]
  apply Finset.prod_congr rfl
  intro t ht
  rw [baseSpecialize, LaurentEnvelope.common_eval]
  simp only [baseUnit_zpow, baseMonomial_map, MultivariateEnvelope.commonPolynomial,
    MultivariateEnvelope.multiplier, MultivariateEnvelope.quantumBinomial,
    AffineMonomial.positive, AffineMonomial.negative]
  have hval : (baseUnit (r := r) v hv).val = C v := rfl
  have hinv : (baseUnit (r := r) v hv)⁻¹.val = C v⁻¹ := rfl
  rw [hval, hinv, ← map_sub]

theorem baseRadius_nonneg (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) : 0 ≤ baseRadius I a bound := by
  apply Finset.sum_nonneg
  intro t ht
  apply mul_nonneg (Int.natCast_nonneg _)
  unfold LaurentEnvelope.radiusBudget
  have := abs_nonneg (a t).constant
  have := le_max_left (1 : ℤ)
    (max |(a t).shiftLower bound| |(a t).shiftUpper bound|)
  omega

/-- Clearing the common base-v Laurent shift produces actual polynomial
numerators with a source-derived base-v degree bound. This is the input needed
for bounded polynomial minors; no recurrence coefficients are assumed. -/
theorem exists_bounded_base_polynomial (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    ∃ p : Polynomial (BaseCoefficientRing r),
      p.natDegree ≤ 2*(baseRadius I a bound).toNat ∧
      baseNumerator I a bound s =
        LaurentPolynomial.T (-baseRadius I a bound) * Polynomial.toLaurent p := by
  let B := baseRadius I a bound
  have hB := baseRadius_nonneg I a bound
  have hcast : (B.toNat : ℤ) = B := Int.toNat_of_nonneg hB
  have hb : JonesRec.Recon.InBand (baseNumerator I a bound s) (-B) (2*B.toNat+1) := by
    have h := (baseNumerator_support I a bound s hs).inBand
    convert h using 1
    omega
  let p := JonesRec.Recon.bandPoly (baseNumerator I a bound s) (-B) (2*B.toNat+1)
  refine ⟨p, ?_, JonesRec.Recon.eq_T_mul_toLaurent_bandPoly hb⟩
  by_cases hp : p = 0
  · simp [hp]
  · have hd := JonesRec.Recon.degree_bandPoly_lt
      (baseNumerator I a bound s) (-B) (2*B.toNat+1)
    have : p.natDegree < 2*B.toNat+1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hd
    omega

end
end JonesRec.Holonomic.ReciprocalProduct
