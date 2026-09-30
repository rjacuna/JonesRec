import JonesRec.Ore.Sys.Local
import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# The system route: bridges from the valuations of S6/S7′ to `ord0` and `degInf` (S8, part 5)

`Sys/ValQ.lean` states its bounds with `v0 g = onQ g ((Polynomial.idealX ℚ).valuation (RatFunc ℚ))` (the
`x`-adic valuation) and `vInf g = onQ g (RatFunc.inftyValuation ℚ)`, where `onQ g V a = V ((QRat.ofRat g).symm a)`
(`onQ_apply`, by `rfl`).  With `toRat a = (QRat.ofRat q).symm a` (`Sys/Local.lean`):

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `intValuation_idealX`: the `x`-adic valuation of a nonzero polynomial is `exp (-(its trailing degree))`.
* `valX_toRat`: `v_X (c) = exp (-ord0 c)` for `c ≠ 0`, so **`valX_le_exp_iff`**: `v_X (c) ≤ exp μ ↔ -μ ≤ ord0 c`.
* `valInf_toRat`: `v_∞ (c) = exp (degInf c)`, so **`valInf_le_exp_iff`**: `v_∞ (c) ≤ exp δ ↔ degInf c ≤ δ`.

These turn `ord0_pl` / `deg_pl` (`Sys/ValQ.lean`) into the pole and degree clauses of `EdgeAt0` / `EdgeAtInf`.
Landed from the L7 pilot S8 (`S8Bridge.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open Polynomial JonesRec.Ore WithZero

variable {K : Type*} [Field K] {q : K}

/-- The `x`-adic valuation of a nonzero polynomial is `exp (-(its trailing degree))`. -/
theorem intValuation_idealX {p : K[X]} (hp : p ≠ 0) :
    (Polynomial.idealX K).intValuation p = exp (-(p.natTrailingDegree : ℤ)) := by
  obtain ⟨p', hp'⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : p'.coeff 0 ≠ 0 := by
    have := coeff_X_pow_mul p' p.natTrailingDegree 0
    rw [zero_add, ← hp'] at this
    rw [← this]
    exact trailingCoeff_nonzero_iff_nonzero.2 hp
  have hX : (Polynomial.idealX K).intValuation X = exp (-1 : ℤ) :=
    (Polynomial.idealX K).intValuation_singleton X_ne_zero (Polynomial.idealX_span K)
  have hp'1 : (Polynomial.idealX K).intValuation p' = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff, Polynomial.idealX_span,
      Ideal.mem_span_singleton, X_dvd_iff]
    exact h0
  conv_lhs => rw [hp']
  rw [map_mul, map_pow, hX, hp'1, mul_one, ← exp_nsmul]
  congr 1
  simp

theorem valX_algebraMap {p : K[X]} (hp : p ≠ 0) :
    (Polynomial.idealX K).valuation (RatFunc K) (algebraMap K[X] (RatFunc K) p) =
      exp (-(p.natTrailingDegree : ℤ)) := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, intValuation_idealX hp]

/-- **The `x`-adic valuation is `exp (-ord0)`.** -/
theorem valX_toRat {c : QRat K q} (hc : c ≠ 0) :
    (Polynomial.idealX K).valuation (RatFunc K) (toRat c) = exp (-ord0 c) := by
  obtain ⟨p, r, hp, hr, h⟩ := exists_rep hc
  have hrat : toRat c = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) r := by
    rw [h, ιQ_div_eq]; rfl
  rw [hrat, map_div₀, valX_algebraMap hp, valX_algebraMap hr, ord0_eq hp hr h, ← exp_sub]
  congr 1; ring

theorem valX_le_exp_iff {c : QRat K q} (hc : c ≠ 0) (μ : ℤ) :
    (Polynomial.idealX K).valuation (RatFunc K) (toRat c) ≤ exp μ ↔ -μ ≤ ord0 c := by
  rw [valX_toRat hc, exp_le_exp]; omega

/-- **The valuation at `∞` is `exp degInf`.** -/
theorem valInf_toRat [DecidableEq (RatFunc K)] {c : QRat K q} (hc : c ≠ 0) :
    RatFunc.inftyValuation K (toRat c) = exp (degInf c) := by
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero (F := K) (toRat_ne_zero hc)]; rfl

theorem valInf_le_exp_iff [DecidableEq (RatFunc K)] {c : QRat K q} (hc : c ≠ 0) (δ : ℤ) :
    RatFunc.inftyValuation K (toRat c) ≤ exp δ ↔ degInf c ≤ δ := by
  rw [valInf_toRat hc, exp_le_exp]

end JonesRec.Ore.Sys
