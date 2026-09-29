import JonesRec.Recon.CoeffP.Norm
import JonesRec.Recon.CoeffLinM
import JonesRec.Recon.Plat.Bound
import JonesRec.Recon.Plat.QVariable

/-!
# The linear-exponent coefficient bound `(n + 1)^{b - 1} · 3^{n |w|}` for plats

The plat analogue of `CoeffLinM.lean`.  `skein/modjones.py` lifts the coefficients of the coloured Jones polynomial
from their residues modulo a product of primes, so a certified run needs a proved bound on their size.  The crude
bound of `Plat/Bound.lean`, `jonesCoeffBoundCrudeP P n = 3^{|w| n²} · 2^{n |E|} · 4^{k n}`, has an exponent quadratic
in `n`.  This file proves the bound with an exponent linear in `n`, for every plat knot `P` on `2b` strands with any
non-crossing cup and cap pairings:

* `jonesCoeffBoundLinP P n = (n + 1)^{b - 1} · 3^{n |w|}`, `|w|` the number of letters of the braid word of `P`.
* `abs_coeff_jonesPolyP_le_lin`: for a plat knot `P` (`IsPlatKnot P`), every coefficient of the Laurent polynomial
  `jonesPolyP P n` in `A` has absolute value at most `jonesCoeffBoundLinP P n`.
* `abs_coeff_jonesQP_le_lin`: the same for every coefficient of `jonesQP P n`, the polynomial in `q = A⁻⁴`
  (`Plat/QVariable.lean`), under the plat parity `PlatParity P`, since its coefficient of `q^j` is that of `A^{-4j}`
  (`jonesQP_coeff`).
* `jonesCoeffBoundLinP_le_crude`: the linear bound is at most the crude one, for every plat and colour.
* `jonesCoeffBoundLinP_ofBraid`: on the nested plat `Plat.ofBraid (k + 1) w` of a braid on `k + 1` strands the bound
  is the Markov one, `jonesCoeffBoundLinM k w n`.

**The proof.**  It is the discrete Cauchy bound of `CoeffLin.lean`.  `jonesPolyP P n` lives in the band of `2R + 1`
exponents starting at `-R`, `R = jonesRadiusP P n` (`jonesPolyP_inBand`).  Take `K = 2R + 1` and
`ω = exp(2πi / K)`.  Each coefficient is the discrete Fourier average of the values on the grid `exp(i) ω^j`,
`j < K`, of the unit circle, so it is bounded by the largest of those values (`abs_coeff_le_of_expGrid`).  At each
grid point `‖jonesPolyP P n‖ ≤ (n + 1)^{b - 1} · 3^{n |w|}` (`CoeffP.norm_jonesPolyP_eval_expGrid_le`,
`Recon/CoeffP/Norm.lean`: the highest-weight sum of `Recon/CoeffP/Cut.lean` with one cut cup, each uncut cup
costing `n + 1`, each cabled crossing `3^n` and the caps at most `1`, `Recon/CoeffP/Model.lean`).

The crude bound `abs_coeff_jonesPolyP_le` stays; it holds for every plat, not only for plat knots.
-/

namespace JonesRec.Recon

open Complex JonesRec.TLC JonesRec.Engine.Plat

/-- The linear-exponent coefficient bound `(n + 1)^{b - 1} · 3^{n |w|}` for a plat on `2b` strands with braid word
`w`. -/
def jonesCoeffBoundLinP (P : Engine.Plat) (n : ℕ) : ℕ := (n + 1) ^ (P.b - 1) * 3 ^ (n * P.word.length)

/-- On the nested plat of a braid on `k + 1` strands the plat bound is the Markov bound `jonesCoeffBoundLinM`. -/
theorem jonesCoeffBoundLinP_ofBraid (k : ℕ) (w : List ℤ) (n : ℕ) :
    jonesCoeffBoundLinP (Engine.Plat.ofBraid (k + 1) w) n = jonesCoeffBoundLinM k w n := rfl

/-- The linear bound is at most the crude bound `jonesCoeffBoundCrudeP` of `Plat/Bound.lean`, for every plat. -/
theorem jonesCoeffBoundLinP_le_crude (P : Engine.Plat) (n : ℕ) :
    jonesCoeffBoundLinP P n ≤ jonesCoeffBoundCrudeP P n := by
  rw [jonesCoeffBoundLinP, jonesCoeffBoundCrudeP]
  have h1 : (n + 1) ^ (P.b - 1) ≤ 4 ^ (P.k * n) := by
    calc (n + 1) ^ (P.b - 1) ≤ (4 ^ n) ^ (P.b - 1) := by
          refine Nat.pow_le_pow_left ?_ _
          calc n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
            _ ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = 4 ^ (n * (P.b - 1)) := by rw [← pow_mul]
      _ ≤ 4 ^ (P.k * n) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [Engine.Plat.k, mul_comm]
          exact Nat.mul_le_mul_right n (by omega)
  have h2 : 3 ^ (n * P.word.length) ≤ 3 ^ (P.word.length * n ^ 2) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [mul_comm, sq, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ hn
  have h3 : 1 ≤ 2 ^ (n * (Eword P).length) := Nat.one_le_two_pow
  calc (n + 1) ^ (P.b - 1) * 3 ^ (n * P.word.length)
      ≤ 4 ^ (P.k * n) * 3 ^ (P.word.length * n ^ 2) := Nat.mul_le_mul h1 h2
    _ = 3 ^ (P.word.length * n ^ 2) * 1 * 4 ^ (P.k * n) := by ring
    _ ≤ 3 ^ (P.word.length * n ^ 2) * 2 ^ (n * (Eword P).length) * 4 ^ (P.k * n) := by gcongr

/-- **Every coefficient of `jonesPolyP P n` of a plat knot is at most `(n + 1)^{b - 1} · 3^{n |w|}` in absolute
value**: the discrete Cauchy bound on the grid `exp(i) ω^j`, `ω = exp(2πi / (2R + 1))`, with the value bound
`CoeffP.norm_jonesPolyP_eval_expGrid_le`. -/
theorem abs_coeff_jonesPolyP_le_lin (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (e : ℤ) :
    |(jonesPolyP P n).coeff e| ≤ jonesCoeffBoundLinP P n := by
  set K := 2 * jonesRadiusP P n + 1 with hKdef
  have hK : 0 < K := by omega
  have hω : IsPrimitiveRoot (exp (2 * Real.pi * I / K)) K := isPrimitiveRoot_exp K hK.ne'
  have h := abs_coeff_le_of_expGrid hK (jonesPolyP_inBand P n) hω _
    (fun i _ u hu => CoeffP.norm_jonesPolyP_eval_expGrid_le P hP n hK hω i u hu) e
  rw [jonesCoeffBoundLinP]
  exact_mod_cast h

/-- **Every coefficient of `jonesQP P n`**, the coloured Jones polynomial of a plat knot with the plat parity in
`q = A⁻⁴`, is at most `(n + 1)^{b - 1} · 3^{n |w|}` in absolute value. -/
theorem abs_coeff_jonesQP_le_lin (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) (j : ℤ) :
    |(jonesQP P n).coeff j| ≤ jonesCoeffBoundLinP P n := by
  rw [jonesQP_coeff P hP hpar n j]
  exact abs_coeff_jonesPolyP_le_lin P hP n _

end JonesRec.Recon

#print axioms JonesRec.Recon.jonesCoeffBoundLinP_ofBraid
#print axioms JonesRec.Recon.jonesCoeffBoundLinP_le_crude
#print axioms JonesRec.Recon.abs_coeff_jonesPolyP_le_lin
#print axioms JonesRec.Recon.abs_coeff_jonesQP_le_lin
