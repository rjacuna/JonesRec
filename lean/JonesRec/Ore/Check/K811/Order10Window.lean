import JonesRec.Ore.Check.K811.Link
import JonesRec.Ore.Check.K811.EpsCert
import JonesRec.Ore.Check.K811.Jones113ResidualValue

/-! Conditional minimality assembly using the actual modular residual witness.
The input all-index annihilation premise remains explicit. The five remaining
orders also remain explicit until the full class and orbit coverage is checked.
No exact rational sample table or sample-to-annihilation inference is used. -/
namespace JonesRec.Ore.Check.K811
open Filter JonesRec.Ore JonesRec.Ore.ListPoly

/-- The existing cofactor argument only needs a nonzero residual germ. -/
theorem Hs10_of_Rop_nonzero (f : ℕ → LaurentPolynomial ℤ)
    (hR : Rop • (fAt 2 f : Gm ℚ) ≠ 0) :
    ∀ Yb Gb : Dg 2, ExactOrd Gb 10 → specAt 2 Ahat = Yb * Gb →
      Gb • (fAt 2 f : Gm ℚ) ≠ 0 := by
  intro Yb Gb hG hfac
  exact not_smul_of_leftFactor_noRightFactor ((2 : ℤ) : ℚ)
    (SkewPolynomial.C Dsc * (specAt 2 Ahat : Dg ((2 : ℤ) : ℚ))) Xop Rop 10
    (by norm_num) specAt_scaled_tc Xop_exactOrd specAt_eq
    (fAt 2 f : Gm ℚ) hR Rop_no_rightFactor_9
    (SkewPolynomial.C Dsc * Yb) Gb hG (by rw [hfac, mul_assoc])

theorem frequently_ne_zero_of_Rop_nonzero (f : ℕ → LaurentPolynomial ℤ)
    (hR : Rop • (fAt 2 f : Gm ℚ) ≠ 0) : ∃ᶠ N in atTop, f N ≠ 0 := by
  intro h
  apply hR
  have h2 : (fAt 2 f : Gm ℚ) = 0 := by
    rw [germ_eq_zero_iff]
    filter_upwards [h] with N hN
    rw [not_not] at hN
    rw [fAt_of_ne (by norm_num), hN, map_zero]
  rw [h2, smul_zero]

/-- A generic Laurent sequence API with a checked nonzero residual instead of
an exact rational table. The remaining five factor-order exclusions are explicit. -/
theorem ann_eq_span_of_remaining_window (f : ℕ → LaurentPolynomial ℤ)
    (hAf : PointwiseAnn f) (hR : Rop • (fAt 2 f : Gm ℚ) ≠ 0)
    (Hrest : ∀ s ∈ ({1, 2, 3, 11, 12} : Finset ℕ),
      ∀ Yb Gb : Dg 2, ExactOrd Gb s → specAt 2 Ahat = Yb * Gb →
        Gb • (fAt 2 f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {Ahat.1} := by
  refine ann_eq_span_of_certificate f Ahat 13 Ahat_exactOrd (Ahat_smul_germQ f hAf)
    (frequently_ne_zero_of_Rop_nonzero f hR) eps_natDegree {1, 2, 3, 10, 11, 12}
    eps_divisors 2 specAt_lc ?_
  intro s hs
  by_cases h10 : s = 10
  · subst h10; exact Hs10_of_Rop_nonzero f hR
  · exact Hrest s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; omega)

/-- The actual colored-plat residual equals22 mod113 independently. Only the
input operator's all-index annihilation and the five unfinished exclusions remain. -/
theorem conditional_actual_ann_eq_span_of_remaining
    (hAf : PointwiseAnn Jones113.actualSequence)
    (Hrest : ∀ s ∈ ({1, 2, 3, 11, 12} : Finset ℕ),
      ∀ Yb Gb : Dg 2, ExactOrd Gb s → specAt 2 Ahat = Yb * Gb →
        Gb • (fAt 2 Jones113.actualSequence : Gm ℚ) ≠ 0) :
    ann (germQ Jones113.actualSequence) = Submodule.span Dq {Ahat.1} :=
  ann_eq_span_of_remaining_window Jones113.actualSequence hAf
    (Jones113.actual_Rop_smul_ne_zero hAf) Hrest

end JonesRec.Ore.Check.K811
#print axioms JonesRec.Ore.Check.K811.Hs10_of_Rop_nonzero
#print axioms JonesRec.Ore.Check.K811.frequently_ne_zero_of_Rop_nonzero
#print axioms JonesRec.Ore.Check.K811.ann_eq_span_of_remaining_window
#print axioms JonesRec.Ore.Check.K811.conditional_actual_ann_eq_span_of_remaining
