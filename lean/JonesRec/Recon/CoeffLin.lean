import JonesRec.Recon.Coeff.Norm
import JonesRec.Recon.Coeff.DFT
import JonesRec.Recon.QVariable

/-!
# The linear-exponent coefficient bound `(n + 1)² · 3^{n |w|}`

`skein/modjones.py` lifts the coefficients of the coloured Jones polynomial from their residues modulo a product of
primes, so a certified run needs a proved bound on their size: `pipeline_sound_q` asks for `2B < ∏ p`.  The bound of
`JonesBound.lean`, `jonesCoeffBound w n = 3^{|w| n²} · 16^n`, has an exponent quadratic in `n`, which makes the prime
count grow like `n²`.  This file proves the bound with an exponent linear in `n`:

* `jonesCoeffBoundLin w n = (n + 1)² · 3^{n |w|}`.
* `abs_coeff_jonesPoly_le_lin`: for a 3-braid knot word `w` (`IsKnotWord w`), every coefficient of the Laurent
  polynomial `jonesPoly w n` in `A` has absolute value at most `jonesCoeffBoundLin w n`.
* `abs_coeff_jonesQ_le_lin`: the same for every coefficient of `jonesQ w n`, the polynomial in `q = A⁻⁴` that
  `modjones.py` interpolates (`QVariable.lean`), since its coefficient of `q^j` is that of `A^{-4j}`
  (`jonesQ_coeff`).

**The proof.**  It is the discrete Cauchy bound.  `jonesPoly w n` lives in the band of `2R + 1` exponents starting at
`-R`, `R = jonesRadius w n` (`jonesPoly_inBand`).  Take `K = 2R + 1` and `ω = exp(2πi / K)`, a primitive `K`-th root of
unity.  Each coefficient is the discrete Fourier average of the values on the grid `exp(i) ω^k`, `k < K`, of the unit
circle (`coeff_dft`), so it is bounded by the largest of those values (`abs_coeff_le_of_expGrid`).  The grid points
are engine-generic at every order (`grid_qint_ne_zero`), and at each of them `‖jonesPoly w n‖ ≤ (n + 1)² · 3^{n |w|}`
(`norm_jonesPoly_eval_expGrid_le`, `Coeff/Norm.lean`: the highest-weight trace in the tensor model, with the
Γ-weighted norm costing `3^n` per cabled crossing).

The crude bound `abs_coeff_jonesPoly_le` stays; it holds for every word, not only for knot words.
-/

namespace JonesRec.Recon

open Complex

/-- The linear-exponent coefficient bound `(n + 1)² · 3^{n |w|}`.  `modjones.py` mirrors it as
`lean_coeff_bound(word, n, 'lin')`. -/
def jonesCoeffBoundLin (w : List ℤ) (n : ℕ) : ℕ := (n + 1) ^ 2 * 3 ^ (n * w.length)

/-- Every coefficient of `jonesPoly w n` of a 3-braid knot word is at most `(n + 1)² · 3^{n |w|}` in absolute
value: the discrete Cauchy bound on the grid `exp(i) ω^k`, `ω = exp(2πi / (2R + 1))`, with the value bound
`norm_jonesPoly_eval_expGrid_le`. -/
theorem abs_coeff_jonesPoly_le_lin (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (e : ℤ) :
    |(jonesPoly w n).coeff e| ≤ jonesCoeffBoundLin w n := by
  set K := 2 * jonesRadius w n + 1 with hKdef
  have hK : 0 < K := by omega
  have hω : IsPrimitiveRoot (exp (2 * Real.pi * I / K)) K := isPrimitiveRoot_exp K hK.ne'
  have h := abs_coeff_le_of_expGrid hK (jonesPoly_inBand w n) hω _
    (fun k _ u hu => Coeff.norm_jonesPoly_eval_expGrid_le w hw n hK hω k u hu) e
  rw [jonesCoeffBoundLin]
  exact_mod_cast h

/-- Every coefficient of `jonesQ w n`, the coloured Jones polynomial of a 3-braid knot word in `q = A⁻⁴`, is at most
`(n + 1)² · 3^{n |w|}` in absolute value. -/
theorem abs_coeff_jonesQ_le_lin (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (j : ℤ) :
    |(jonesQ w n).coeff j| ≤ jonesCoeffBoundLin w n := by
  rw [jonesQ_coeff w hw n j]
  exact abs_coeff_jonesPoly_le_lin w hw n _

end JonesRec.Recon

#print axioms JonesRec.Recon.abs_coeff_jonesPoly_le_lin
#print axioms JonesRec.Recon.abs_coeff_jonesQ_le_lin
