import JonesRec.Ore.Check.DCurv811Data
import JonesRec.Ore.CertFp

/-!
# The d-curvature certificate for `R(8_11)`: `g5` is irreducible

`g5_irreducible`, by Rabin's test in matrix form for the prime degree `5` (`CertFp.irreducible_of_chain_prime`,
`JonesRec/Ore/CertFp.lean`): the companion matrix `A_g5` has characteristic polynomial `g5` (LU certificates at
`t = 1, …, 5`), the chain `B_g5 j = A_g5 ^ (89 ^ j)` returns to `A_g5` at `j = 5`, and `B_g5 1 - A_g5` has the
explicit inverse `Binv_g5`.  Every matrix identity is checked by `decide +kernel`.
-/

set_option maxRecDepth 100000

namespace JonesRec.Ore.Check.DCurv811

open Polynomial JonesRec.Ore.CertFp

/-- The companion matrix of `g5`. -/
def A_g5 : Matrix (Fin 5) (Fin 5) (ZMod 89) := !![0, 0, 0, 0, 60; 1, 0, 0, 0, 19; 0, 1, 0, 0, 69; 0, 0, 1, 0, 4; 0, 0, 0, 1, 32]
/-- The evaluation points `t = 1, …, 5`. -/
def ts_g5 : Fin 5 → ZMod 89 := ![1, 2, 3, 4, 5]
/-- LU certificates for `charpoly A_g5`: lower factors. -/
def Ls_g5 : Fin 5 → Matrix (Fin 5) (Fin 5) (ZMod 89) := ![!![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 1, 1, 1, 0, 0; 1, 1, 1, 1, 0; 1, 1, 1, 1, 1], !![1, 0, 0, 0, 0; 45, 1, 0, 0, 0; 67, 45, 1, 0, 0; 78, 67, 45, 1, 0; 39, 78, 67, 45, 1], !![1, 0, 0, 0, 0; 30, 1, 0, 0, 0; 10, 30, 1, 0, 0; 33, 10, 30, 1, 0; 11, 33, 10, 30, 1], !![1, 0, 0, 0, 0; 67, 1, 0, 0, 0; 39, 67, 1, 0, 0; 32, 39, 67, 1, 0; 8, 32, 39, 67, 1], !![1, 0, 0, 0, 0; 18, 1, 0, 0, 0; 57, 18, 1, 0, 0; 47, 57, 18, 1, 0; 45, 47, 57, 18, 1]]
/-- LU certificates for `charpoly A_g5`: upper factors. -/
def Us_g5 : Fin 5 → Matrix (Fin 5) (Fin 5) (ZMod 89) := ![!![1, 0, 0, 0, 29; 0, 1, 0, 0, 10; 0, 0, 1, 0, 30; 0, 0, 0, 1, 26; 0, 0, 0, 0, 84], !![2, 0, 0, 0, 29; 0, 2, 0, 0, 40; 0, 0, 2, 0, 40; 0, 0, 0, 2, 16; 0, 0, 0, 0, 67], !![3, 0, 0, 0, 29; 0, 3, 0, 0, 50; 0, 0, 3, 0, 7; 0, 0, 0, 3, 28; 0, 0, 0, 0, 10], !![4, 0, 0, 0, 29; 0, 4, 0, 0, 55; 0, 0, 4, 0, 56; 0, 0, 0, 4, 10; 0, 0, 0, 0, 19], !![5, 0, 0, 0, 29; 0, 5, 0, 0, 58; 0, 0, 5, 0, 85; 0, 0, 0, 5, 13; 0, 0, 0, 0, 29]]
/-- The Frobenius chain `B j = A ^ (89 ^ j)`, `j = 0, …, 5`. -/
def B_g5 : Fin 6 → Matrix (Fin 5) (Fin 5) (ZMod 89) := ![!![0, 0, 0, 0, 60; 1, 0, 0, 0, 19; 0, 1, 0, 0, 69; 0, 0, 1, 0, 4; 0, 0, 0, 1, 32], !![23, 35, 77, 60, 13; 86, 86, 49, 7, 30; 11, 15, 1, 29, 62; 82, 43, 32, 5, 18; 8, 71, 1, 64, 6], !![45, 4, 65, 83, 19; 2, 70, 32, 72, 46; 51, 60, 78, 34, 36; 39, 75, 5, 42, 59; 6, 53, 80, 73, 64], !![35, 85, 17, 58, 48; 3, 10, 80, 68, 2; 7, 34, 34, 31, 52; 84, 72, 47, 26, 52; 83, 70, 87, 72, 16], !![18, 54, 19, 66, 38; 86, 44, 17, 31, 81; 20, 68, 8, 84, 48; 62, 77, 4, 48, 45; 81, 73, 10, 57, 3], !![0, 0, 0, 0, 60; 1, 0, 0, 0, 19; 0, 1, 0, 0, 69; 0, 0, 1, 0, 4; 0, 0, 0, 1, 32]]
/-- The inverse of `A ^ 89 - A`. -/
def Binv_g5 : Matrix (Fin 5) (Fin 5) (ZMod 89) := !![78, 84, 27, 19, 31; 24, 69, 8, 79, 57; 53, 85, 60, 61, 39; 58, 23, 69, 85, 69; 37, 85, 73, 2, 60]

/-- **`g5` is irreducible over `𝔽_89`.** -/
theorem g5_irreducible : Irreducible g5 := by
  have hA : A_g5.charpoly = g5 := by
    refine charpoly_eq_of_LU A_g5 g5 g5_monic g5_deg ts_g5 (by decide) Ls_g5 Us_g5
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    intro k
    fin_cases k <;> simp only [g5, eval_mul, eval_pow, eval_add, eval_C, eval_X] <;> decide +kernel
  exact irreducible_of_chain_prime 89 (ZMod.card 89) (by norm_num) g5 g5_monic g5_deg A_g5 hA B_g5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Binv_g5 (by decide +kernel)

end JonesRec.Ore.Check.DCurv811
