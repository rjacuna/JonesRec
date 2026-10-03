import JonesRec.Ore.Minimal

/-! A single exact specialization can certify a generic minimal-order lower
bound. The Gauss-normalization theorem already preserves the order of a
hypothetical right factor when the input operator's leading coefficient does
not vanish. No bound on the hypothetical annihilator's q-degree is needed.

The specialized lower bound must be about the entire sequence germ, rather
than finitely many samples. Generic annihilation of the input remains an
explicit premise. -/
namespace JonesRec.Ore
open SkewPolynomial

/-- Lift a specialized lower-order exclusion to the generic annihilator ideal.
The specialized proposed operator need not itself be assumed to annihilate:
only its lower-order exclusion and the generic input annihilation are used. -/
theorem ann_eq_span_of_specialized_lower_bound
    (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (horder : ExactOrd A.1 r) (hann : A.1 • germQ f = 0)
    (g : ℚ) [QGeneric g] (hlc : (specAt g A).coeff r ≠ 0)
    (hlower : ∀ B : Dg g, OrdLT B r → B • (fAt g f : Gm ℚ) = 0 → B = 0) :
    ann (germQ f) = Submodule.span Dq {A.1} := by
  apply ann_eq_span_of_no_rightFactor A.1 r horder hann
  intro s hs
  apply no_rightFactor_of_spec g f A r s horder hlc
  intro Y G hG _ hGF
  exact hG.ne_zero (hlower G (hG.1.mono (by omega)) hGF)

/-- The same specialized lower bound excludes every generic nonzero operator
of lower E-order. This is stronger than pointwise exclusion. -/
theorem no_lower_of_specialized_lower_bound
    (f : ℕ → LaurentPolynomial ℤ) (A : {A : Dq // IntCoeffs A}) (r : ℕ)
    (horder : ExactOrd A.1 r) (hann : A.1 • germQ f = 0)
    (g : ℚ) [QGeneric g] (hlc : (specAt g A).coeff r ≠ 0)
    (hlower : ∀ B : Dg g, OrdLT B r → B • (fAt g f : Gm ℚ) = 0 → B = 0) :
    ∀ B : Dq, OrdLT B r → B • germQ f = 0 → B = 0 := by
  apply no_lower_of_no_rightFactor A.1 r hann
  intro s hs
  apply no_rightFactor_of_spec g f A r s horder hlc
  intro Y G hG _ hGF
  exact hG.ne_zero (hlower G (hG.1.mono (by omega)) hGF)

end JonesRec.Ore
#print axioms JonesRec.Ore.ann_eq_span_of_specialized_lower_bound
#print axioms JonesRec.Ore.no_lower_of_specialized_lower_bound
