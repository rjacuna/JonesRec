import JonesRec.Ore.Check.K811.Window
import JonesRec.Ore.Check.K811.Link
import JonesRec.Ore.Check.K811.EpsCert

/-!
# Order `10` of `Â(8_11)` is excluded (L6)

The first fully formal exclusion of one order of the minimal annihilator.  Hypotheses (the design decision L5): `f`
is annihilated by `Â(8_11)` pointwise from `N = 0` (`PointwiseAnn f`: the certified q-holonomic recurrence, not proved
here), and `f N` at `q = 2` is `J2 N` for `N ≤ 12` (a table; for the coloured Jones polynomials, `f N = J_{N+1}`).

* `Hs10`: the hypothesis `Hs` of (M7) for `s = 10` at `g = 2`: no right factor of `Â₂` of exact order `10` kills
  `f₂`.  Proof: `C D · Â₂ = X' R` with `X'` of order `1` (`specAt_eq`), `R • f₂ ≠ 0` (`Rop_smul_ne_zero`, the window),
  and `R` has no right factor of order `9` (`Rop_no_rightFactor_9`, the d-curvature certificate at `(89, 19, 11)`
  linked to `R` by `hM`), so the cofactor split `not_smul_of_leftFactor_noRightFactor` applies to `C D · Â₂`.
* `no_order10_rightFactor`: over `ℚ(q)`, no right factor of `Â(8_11)` of exact order `10` kills `f` ((M4)).
* `ann_eq_span_of_remaining`: (M7) for `Â(8_11)` with everything discharged except `Hs` for the orders
  `1, 2, 3, 11, 12`: `ε` data (`eps_natDegree`, `eps_divisors`), the germ hypothesis, `f` not eventually zero (from the
  window), and order `10`.
-/

namespace JonesRec.Ore.Check.K811

open Filter JonesRec.Ore JonesRec.Ore.ListPoly

/-- **(L6) `Hs 10` for `Â(8_11)` at `q = 2`.** -/
theorem Hs10 (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f) (hval : ∀ N < 13, fAt 2 f N = J2 N) :
    ∀ Yb Gb : Dg 2, ExactOrd Gb 10 → specAt 2 Ahat = Yb * Gb → Gb • (fAt 2 f : Gm ℚ) ≠ 0 := by
  intro Yb Gb hG hfac
  exact not_smul_of_leftFactor_noRightFactor ((2 : ℤ) : ℚ)
    (SkewPolynomial.C Dsc * (specAt 2 Ahat : Dg ((2 : ℤ) : ℚ))) Xop Rop 10 (by norm_num) specAt_scaled_tc
    Xop_exactOrd specAt_eq (fAt 2 f : Gm ℚ) (Rop_smul_ne_zero f hAf hval) Rop_no_rightFactor_9
    (SkewPolynomial.C Dsc * Yb) Gb hG (by rw [hfac, mul_assoc])

/-- **Over `ℚ(q)`: no right factor of `Â(8_11)` of exact order `10` kills `f`.** -/
theorem no_order10_rightFactor (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f)
    (hval : ∀ N < 13, fAt 2 f N = J2 N) : ∀ Y G : Dq, ExactOrd G 10 → Ahat.1 = Y * G → G • germQ f ≠ 0 :=
  no_rightFactor_of_spec 2 f Ahat 13 10 Ahat_exactOrd specAt_lc (Hs10 f hAf hval)

/-- `f` is not eventually zero: otherwise `f₂` would be, and `R • f₂ = 0`. -/
theorem frequently_ne_zero (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f)
    (hval : ∀ N < 13, fAt 2 f N = J2 N) : ∃ᶠ N in atTop, f N ≠ 0 := by
  intro h
  apply Rop_smul_ne_zero f hAf hval
  have h2 : (fAt 2 f : Gm ℚ) = 0 := by
    rw [germ_eq_zero_iff]
    filter_upwards [h] with N hN
    rw [not_not] at hN
    rw [fAt_of_ne (by norm_num), hN, map_zero]
  rw [h2, smul_zero]

/-- **(M7) for `Â(8_11)`, with order `10` and all of `q = 1` discharged**: if no right factor of `Â₂` of exact order
`1, 2, 3, 11` or `12` kills `f₂`, then `Â(8_11)` generates the annihilator ideal of `f`. -/
theorem ann_eq_span_of_remaining (f : ℕ → LaurentPolynomial ℤ) (hAf : PointwiseAnn f)
    (hval : ∀ N < 13, fAt 2 f N = J2 N)
    (Hrest : ∀ s ∈ ({1, 2, 3, 11, 12} : Finset ℕ),
      ∀ Yb Gb : Dg 2, ExactOrd Gb s → specAt 2 Ahat = Yb * Gb → Gb • (fAt 2 f : Gm ℚ) ≠ 0) :
    ann (germQ f) = Submodule.span Dq {Ahat.1} := by
  refine ann_eq_span_of_certificate f Ahat 13 Ahat_exactOrd (Ahat_smul_germQ f hAf)
    (frequently_ne_zero f hAf hval) eps_natDegree {1, 2, 3, 10, 11, 12} eps_divisors 2 specAt_lc ?_
  intro s hs
  by_cases h10 : s = 10
  · subst h10; exact Hs10 f hAf hval
  · exact Hrest s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; omega)

end JonesRec.Ore.Check.K811
