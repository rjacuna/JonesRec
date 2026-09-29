import JonesRec.Recon.CoeffM.Norm
import JonesRec.Recon.CoeffLin
import JonesRec.Recon.MStrand.Bound
import JonesRec.Recon.MStrand.QVariable

/-!
# The linear-exponent coefficient bound `(n + 1)^k · 3^{n |w|}` on `m = k + 1` strands

The `m`-strand analogue of `CoeffLin.lean`.  `skein/modjones.py` lifts the coefficients of the coloured Jones
polynomial from their residues modulo a product of primes, so a certified run needs a proved bound on their size.  The
crude bound of `MStrand/Bound.lean`, `jonesCoeffBoundCrudeM k w n = 3^{|w| n²} · 4^{k n}`, has an exponent quadratic
in `n`.  This file proves the bound with an exponent linear in `n`, for every knot word on `k + 1` strands:

* `jonesCoeffBoundLinM k w n = (n + 1)^k · 3^{n |w|}`.
* `abs_coeff_jonesPolyM_le_lin`: for a valid knot word `w` on `k + 1` strands (`Valid k w`, `IsKnotWordM k w`), every
  coefficient of the Laurent polynomial `jonesPolyM k w n` in `A` has absolute value at most
  `jonesCoeffBoundLinM k w n`.
* `abs_coeff_jonesQM_le_lin`: the same for every coefficient of `jonesQM k w n`, the polynomial in `q = A⁻⁴`
  (`MStrand/QVariable.lean`), since its coefficient of `q^j` is that of `A^{-4j}` (`jonesQM_coeff`).
* `jonesCoeffBoundLinM_two`: at `k = 2` the bound is the 3-strand `jonesCoeffBoundLin`.

**The proof.**  It is the discrete Cauchy bound of `CoeffLin.lean`.  `jonesPolyM k w n` lives in the band of `2R + 1`
exponents starting at `-R`, `R = jonesRadiusM k w n` (`jonesPolyM_inBand`).  Take `K = 2R + 1` and
`ω = exp(2πi / K)`.  Each coefficient is the discrete Fourier average of the values on the grid `exp(i) ω^j`,
`j < K`, of the unit circle, so it is bounded by the largest of those values (`abs_coeff_le_of_expGrid`).  The grid
points are generic at every order (`grid_qint_ne_zero`), in particular at the order `2(k + 1)n + 2` of the
`m`-strand highest-weight formula, and at each of them `‖jonesPolyM k w n‖ ≤ (n + 1)^k · 3^{n |w|}`
(`norm_jonesPolyM_eval_expGrid_le`, `CoeffM/Norm.lean`).

The crude bound `abs_coeff_jonesPolyM_le` stays; it holds for every word, not only for knot words.
-/

namespace JonesRec.Recon

open Complex JonesRec.TLC

/-- The linear-exponent coefficient bound `(n + 1)^k · 3^{n |w|}` for a word on `k + 1` strands. -/
def jonesCoeffBoundLinM (k : ℕ) (w : List ℤ) (n : ℕ) : ℕ := (n + 1) ^ k * 3 ^ (n * w.length)

/-- At `k = 2` (three strands) the bound is `jonesCoeffBoundLin`. -/
theorem jonesCoeffBoundLinM_two (w : List ℤ) (n : ℕ) : jonesCoeffBoundLinM 2 w n = jonesCoeffBoundLin w n := rfl

/-- **Every coefficient of `jonesPolyM k w n` of a valid knot word on `k + 1` strands is at most
`(n + 1)^k · 3^{n |w|}` in absolute value**: the discrete Cauchy bound on the grid `exp(i) ω^j`,
`ω = exp(2πi / (2R + 1))`, with the value bound `norm_jonesPolyM_eval_expGrid_le`. -/
theorem abs_coeff_jonesPolyM_le_lin (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (e : ℤ) :
    |(jonesPolyM k w n).coeff e| ≤ jonesCoeffBoundLinM k w n := by
  set K := 2 * jonesRadiusM k w n + 1 with hKdef
  have hK : 0 < K := by omega
  have hω : IsPrimitiveRoot (exp (2 * Real.pi * I / K)) K := isPrimitiveRoot_exp K hK.ne'
  have h := abs_coeff_le_of_expGrid hK (jonesPolyM_inBand k w n) hω _
    (fun i _ u hu => CoeffM.norm_jonesPolyM_eval_expGrid_le k w hv hw n hK hω i u hu) e
  rw [jonesCoeffBoundLinM]
  exact_mod_cast h

/-- **Every coefficient of `jonesQM k w n`**, the coloured Jones polynomial of a valid knot word on `k + 1` strands in
`q = A⁻⁴`, is at most `(n + 1)^k · 3^{n |w|}` in absolute value. -/
theorem abs_coeff_jonesQM_le_lin (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (j : ℤ) :
    |(jonesQM k w n).coeff j| ≤ jonesCoeffBoundLinM k w n := by
  rw [jonesQM_coeff k w hv hw n j]
  exact abs_coeff_jonesPolyM_le_lin k w hv hw n _

end JonesRec.Recon

#print axioms JonesRec.Recon.jonesCoeffBoundLinM_two
#print axioms JonesRec.Recon.abs_coeff_jonesPolyM_le_lin
#print axioms JonesRec.Recon.abs_coeff_jonesQM_le_lin
