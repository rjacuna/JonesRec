import Mathlib

/-!
# The d-curvature certificate for `R(8_11)`: the matrix and the factors

`R(8_11)` is the cofactor of order `12` of the specialisation at `q = 2` of the minimal annihilator of the coloured
Jones polynomials of `8_11` (`Â_2 = X · R`, `X` of order `1`).  At `(p, x₀, d) = (89, 19, 11)` (`2^11 = 1` in
`𝔽_89`) its scaled d-curvature matrix is `M = Φ₀(x₀) = C₀(x₀) C₀(2 x₀) ⋯ C₀(2^10 x₀)` over `𝔽_89`
(`JonesRec/Ore/DCurvGlue.lean`), computed outside Lean; that `M` is this product for `R(8_11)` is not proved here
(the data layer of `R(8_11)` over `ℚ` is not formalised yet).  What is proved, in
`JonesRec/Ore/Check/DCurv811.lean`, is that `charpoly M = (X + 47)² f₅ g₅` with `f₅`, `g₅` irreducible, so that no
divisor of `charpoly M` has degree `3`, `4`, `8` or `9`.

This file holds the matrix `M` and the factors `f1 = X + 47`, `f5`, `g5`; the checks are split over
`DCurv811Charpoly.lean`, `DCurv811F5.lean` and `DCurv811G5.lean` so that each Lean process stays small.
-/

namespace JonesRec.Ore.Check.DCurv811

open Polynomial

instance fact_prime_89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩

/-- `Φ₀(x₀) = C₀(x₀) C₀(2x₀) ⋯ C₀(2^10 x₀)` over `𝔽_89` for `R(8_11)` at `x₀ = 19`. -/
def M : Matrix (Fin 12) (Fin 12) (ZMod 89) := !![0, 56, 27, 41, 28, 68, 86, 3, 45, 26, 17, 81; 0, 65, 0, 60, 84, 27, 10, 14, 80, 33, 64, 77; 0, 24, 65, 14, 37, 88, 75, 64, 88, 6, 32, 88; 0, 58, 57, 50, 23, 43, 26, 75, 6, 70, 6, 62; 0, 3, 81, 11, 50, 44, 63, 6, 49, 14, 29, 51; 0, 14, 16, 21, 26, 10, 6, 59, 24, 86, 6, 88; 0, 87, 11, 15, 78, 84, 64, 56, 76, 86, 24, 52; 0, 46, 73, 65, 24, 77, 46, 21, 33, 53, 83, 74; 0, 69, 70, 42, 19, 48, 39, 21, 29, 40, 25, 67; 0, 46, 22, 38, 72, 31, 17, 45, 41, 50, 54, 36; 0, 38, 63, 68, 85, 86, 34, 74, 82, 10, 35, 11; 59, 13, 48, 39, 0, 54, 11, 73, 81, 62, 85, 10]
/-- The factor `X + 47` (a double root of `charpoly M`). -/
noncomputable def f1 : (ZMod 89)[X] := X + C 47
/-- An irreducible quintic factor of `charpoly M`. -/
noncomputable def f5 : (ZMod 89)[X] := X ^ 5 + C 23 * X ^ 4 + C 85 * X ^ 3 + X ^ 2 + C 86 * X + C 33
/-- The other irreducible quintic factor of `charpoly M`. -/
noncomputable def g5 : (ZMod 89)[X] := X ^ 5 + C 57 * X ^ 4 + C 85 * X ^ 3 + C 20 * X ^ 2 + C 70 * X + C 29

theorem f1_monic : f1.Monic := by unfold f1; monicity!
theorem f5_monic : f5.Monic := by unfold f5; monicity!
theorem g5_monic : g5.Monic := by unfold g5; monicity!
theorem f1_deg : f1.natDegree = 1 := by unfold f1; compute_degree!
theorem f5_deg : f5.natDegree = 5 := by unfold f5; compute_degree!
theorem g5_deg : g5.natDegree = 5 := by unfold g5; compute_degree!

end JonesRec.Ore.Check.DCurv811
