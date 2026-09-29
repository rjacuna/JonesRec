import JonesRec.Recon.CoeffP.Cut
import JonesRec.Recon.Coeff.DFT

/-!
# The plat knot polynomial on the grid of the discrete Cauchy bound

The last step of the sharp plat coefficient bound before the Fourier average.  `Recon/CoeffP/Cut.lean` bounds the
integral Laurent polynomial `jonesPolyP P n` of a plat knot at every point `z` of the unit circle at which the quantum
integers `[j]`, `1 ≤ j ≤ n + 2`, do not vanish:

`|jonesPolyP P n (z)| ≤ (n + 1)^{b - 1} · 3^{n |w|}`   (`norm_jonesPolyP_eval_le_sharp`),

where `2b` is the number of strands of `P` and `|w|` the number of letters of its braid word.  This file restates
that bound in the natural-number form of the coefficient bound and on the rotated grid `exp(i) ω^j` of
`Coeff/DFT.lean`, which is the form `abs_coeff_le_of_expGrid` consumes.

* `norm_jonesPolyP_eval_le_nat`: the value bound at a generic unit `z`, with the right-hand side cast from `ℕ`.
* `norm_jonesPolyP_eval_expGrid_le`: the value bound at each grid point `exp(i) ω^j`, `ω` a primitive `K`-th root of
  unity.  The grid lies on the unit circle (`norm_exp_I`, `IsPrimitiveRoot.norm'_eq_one`), and no quantum integer
  vanishes there (`grid_qint_ne_zero`), so the hypotheses of `norm_jonesPolyP_eval_le_sharp` hold at every order.

Nothing new is proved about the plat here: the file is the plat analogue of the last two theorems of
`Recon/CoeffM/Norm.lean`.

**Headlines.** `norm_jonesPolyP_eval_le_nat`, `norm_jonesPolyP_eval_expGrid_le`.
-/

namespace JonesRec.Recon.CoeffP
open JonesRec.TLC JonesRec.Recon.Coeff JonesRec.Engine.Plat

/-- **The plat knot polynomial at a generic unit**, with the bound cast from `ℕ`: for a plat knot `P` and every `z`
on the unit circle with `[j] ≠ 0` for `1 ≤ j ≤ n + 2`, `|jonesPolyP P n (z)| ≤ (n + 1)^{b - 1} · 3^{n |w|}`. -/
theorem norm_jonesPolyP_eval_le_nat (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1)
    (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (z : ℂ) j ≠ 0) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyP P n)‖ ≤
      (((n + 1) ^ (P.b - 1) * 3 ^ (n * P.word.length) : ℕ) : ℝ) := by
  push_cast
  exact norm_jonesPolyP_eval_le_sharp P hP n z hz hq

/-- **The plat knot polynomial on the grid `exp(i) ω^j` of `Coeff/DFT.lean`**, in the form
`abs_coeff_le_of_expGrid` consumes: the grid points lie on the unit circle and no quantum integer vanishes there
(`grid_qint_ne_zero`). -/
theorem norm_jonesPolyP_eval_expGrid_le (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ)
    {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (i : ℕ) (z : ℂˣ)
    (hz : (z : ℂ) = Complex.exp Complex.I * ω ^ i) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyP P n)‖ ≤
      (((n + 1) ^ (P.b - 1) * 3 ^ (n * P.word.length) : ℕ) : ℝ) := by
  refine norm_jonesPolyP_eval_le_nat P hP n z ?_ (fun j hj _ => by rw [hz]; exact grid_qint_ne_zero hK hω i j hj)
  rw [hz, norm_mul, norm_pow, norm_exp_I, hω.norm'_eq_one (by omega), one_pow, one_mul]

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.norm_jonesPolyP_eval_le_nat
#print axioms JonesRec.Recon.CoeffP.norm_jonesPolyP_eval_expGrid_le
