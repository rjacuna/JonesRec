import JonesRec.Ore.ExtPow

/-!
# The system route: the discharge of (M7)'s hypothesis `Hs` for one order (L7, the M7 discharge lemma)

`ann_eq_span_of_certificate` (`Ore/Minimal.lean`, (M7)) needs, for every order `s` that the `ε`-divisor data leave open,
the hypothesis `Hs`: no right factor `G_b` of exact order `s` of `A` (the specialised operator `Â_g`) kills the germ
`u = f_g`.  The system route (`Sys/System.lean`) proves "no right factor of exact order `k`" for an operator; this file
turns that into `Hs`, in the two ways the certificates use:

* **directly** on `A` itself, `k = s` (`Hs_of_noRightFactor`), e.g. order `1` of `Â₂(8_11)` (`8_11_g2.json`,
  `operator: Ahat_g`);
* **through the cofactor** (`Hs_of_cofactor`), `k = s - 1` on `R`, when `C D · A = X · R` with `X` of exact order `1`
  and `R u ≠ 0` (`common.cofactor` of the certificate): a right factor of order `s` of `A` killing `u` would give one
  of order `s - 1` of `R` (`ExtPow`'s `exists_rightFactor_of_leftFactor`, the cofactor split of (M6)).  This is the
  proof of `Check/K811/Order10.lean`'s `Hs10`, for any `s ≥ 2` and any certificate for `R`.

**Headlines** (namespace `JonesRec.Ore.Sys`, `g ∈ ℚ` generic: `[QGeneric g]`).
* **`Hs_of_cofactor`**: `C D · A = X R`, `(C D · A).coeff 0 ≠ 0`, `X` of exact order `1`, `R u ≠ 0`, `s ≥ 2`, and `R`
  without right factors of exact order `s - 1` ⇒ no right factor of `A` of exact order `s` kills `u`.
* **`Hs_of_noRightFactor`**: `A` without right factors of exact order `s` ⇒ none kills `u`.

The statements are `LANDING.md`'s, with the instance argument `[QGeneric g]` added: the action `G • u` of `Dg g` on
germs (`Ore/Germ.lean`) is only defined for generic `g` (`QGeneric.of_rat` for `g ∉ {0, 1, -1}`).
-/

namespace JonesRec.Ore.Sys

open JonesRec.Ore

variable {g : ℚ} [QGeneric g]

/-- **The cofactor route** (`Hs` for order `s ≥ 2` from "no right factor of order `s - 1`" of the cofactor `R`). -/
theorem Hs_of_cofactor (A X R : Dg g) (Dsc : QRat ℚ g) (hAXR : SkewPolynomial.C Dsc * A = X * R)
    (htc : (SkewPolynomial.C Dsc * A).coeff 0 ≠ 0) (hX : ExactOrd X 1) (u : Gm ℚ) (hRu : R • u ≠ 0)
    (s : ℕ) (hs : 2 ≤ s) (hR : ∀ Q B : Dg g, ExactOrd B (s - 1) → R ≠ Q * B) :
    ∀ Yb Gb : Dg g, ExactOrd Gb s → A = Yb * Gb → Gb • u ≠ 0 := by
  intro Yb Gb hG hfac
  exact not_smul_of_leftFactor_noRightFactor g (SkewPolynomial.C Dsc * A) X R s hs htc hX hAXR u hRu hR
    (SkewPolynomial.C Dsc * Yb) Gb hG (by rw [hfac, mul_assoc])

/-- **The direct route** (`Hs` for order `s` from "no right factor of order `s`" of `A` itself). -/
theorem Hs_of_noRightFactor (A : Dg g) (s : ℕ) (hA : ∀ Y G : Dg g, ExactOrd G s → A ≠ Y * G) (u : Gm ℚ) :
    ∀ Yb Gb : Dg g, ExactOrd Gb s → A = Yb * Gb → Gb • u ≠ 0 :=
  fun Yb Gb hG hfac => absurd hfac (hA Yb Gb hG)

end JonesRec.Ore.Sys
