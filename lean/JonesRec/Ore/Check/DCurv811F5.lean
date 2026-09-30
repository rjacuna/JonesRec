import JonesRec.Ore.Check.DCurv811Data
import JonesRec.Ore.CertFp

/-!
# The d-curvature certificate for `R(8_11)`: `f5` is irreducible

`f5_irreducible`, by Rabin's test in matrix form for the prime degree `5` (`CertFp.irreducible_of_chain_prime`,
`JonesRec/Ore/CertFp.lean`): the companion matrix `A_f5` has characteristic polynomial `f5` (LU certificates at
`t = 1, …, 5`), the chain `B_f5 j = A_f5 ^ (89 ^ j)` returns to `A_f5` at `j = 5`, and `B_f5 1 - A_f5` has the
explicit inverse `Binv_f5`.  Every matrix identity is checked by `decide +kernel`.
-/

set_option maxRecDepth 100000

namespace JonesRec.Ore.Check.DCurv811

open Polynomial JonesRec.Ore.CertFp

/-- The companion matrix of `f5`. -/
def A_f5 : Matrix (Fin 5) (Fin 5) (ZMod 89) := !![0, 0, 0, 0, 56; 1, 0, 0, 0, 3; 0, 1, 0, 0, 88; 0, 0, 1, 0, 4; 0, 0, 0, 1, 66]
/-- The evaluation points `t = 1, …, 5`. -/
def ts_f5 : Fin 5 → ZMod 89 := ![1, 2, 3, 4, 5]
/-- LU certificates for `charpoly A_f5`: lower factors. -/
def Ls_f5 : Fin 5 → Matrix (Fin 5) (Fin 5) (ZMod 89) := ![!![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 1, 1, 1, 0, 0; 1, 1, 1, 1, 0; 1, 1, 1, 1, 1], !![1, 0, 0, 0, 0; 45, 1, 0, 0, 0; 67, 45, 1, 0, 0; 78, 67, 45, 1, 0; 39, 78, 67, 45, 1], !![1, 0, 0, 0, 0; 30, 1, 0, 0, 0; 10, 30, 1, 0, 0; 33, 10, 30, 1, 0; 11, 33, 10, 30, 1], !![1, 0, 0, 0, 0; 67, 1, 0, 0, 0; 39, 67, 1, 0, 0; 32, 39, 67, 1, 0; 8, 32, 39, 67, 1], !![1, 0, 0, 0, 0; 18, 1, 0, 0, 0; 57, 18, 1, 0, 0; 47, 57, 18, 1, 0; 45, 47, 57, 18, 1]]
/-- LU certificates for `charpoly A_f5`: upper factors. -/
def Us_f5 : Fin 5 → Matrix (Fin 5) (Fin 5) (ZMod 89) := ![!![1, 0, 0, 0, 33; 0, 1, 0, 0, 30; 0, 0, 1, 0, 31; 0, 0, 0, 1, 27; 0, 0, 0, 0, 51], !![2, 0, 0, 0, 33; 0, 2, 0, 0, 58; 0, 0, 2, 0, 30; 0, 0, 0, 2, 11; 0, 0, 0, 0, 75], !![3, 0, 0, 0, 33; 0, 3, 0, 0, 8; 0, 0, 3, 0, 63; 0, 0, 0, 3, 17; 0, 0, 0, 0, 2], !![4, 0, 0, 0, 33; 0, 4, 0, 0, 72; 0, 0, 4, 0, 19; 0, 0, 0, 4, 23; 0, 0, 0, 0, 55], !![5, 0, 0, 0, 33; 0, 5, 0, 0, 57; 0, 0, 5, 0, 48; 0, 0, 0, 5, 59; 0, 0, 0, 0, 22]]
/-- The Frobenius chain `B j = A ^ (89 ^ j)`, `j = 0, …, 5`. -/
def B_f5 : Fin 6 → Matrix (Fin 5) (Fin 5) (ZMod 89) := ![!![0, 0, 0, 0, 56; 1, 0, 0, 0, 3; 0, 1, 0, 0, 88; 0, 0, 1, 0, 4; 0, 0, 0, 1, 66], !![47, 15, 41, 9, 34; 8, 78, 76, 24, 14; 35, 57, 28, 52, 52; 80, 17, 79, 35, 29; 40, 50, 24, 61, 56], !![22, 20, 41, 66, 81; 53, 4, 81, 35, 2; 15, 59, 43, 83, 86; 1, 80, 81, 35, 57; 83, 50, 87, 38, 51], !![56, 77, 52, 71, 49; 42, 49, 48, 86, 18; 6, 74, 29, 7, 74; 85, 56, 65, 15, 55; 57, 20, 41, 12, 6], !![30, 66, 44, 32, 47; 74, 24, 62, 33, 52; 33, 76, 55, 36, 56; 12, 25, 41, 70, 33; 87, 58, 26, 66, 65], !![0, 0, 0, 0, 56; 1, 0, 0, 0, 3; 0, 1, 0, 0, 88; 0, 0, 1, 0, 4; 0, 0, 0, 1, 66]]
/-- The inverse of `A ^ 89 - A`. -/
def Binv_f5 : Matrix (Fin 5) (Fin 5) (ZMod 89) := !![25, 80, 40, 30, 53; 77, 42, 44, 13, 9; 78, 12, 54, 53, 20; 59, 71, 53, 18, 25; 65, 77, 80, 82, 1]

/-- **`f5` is irreducible over `𝔽_89`.** -/
theorem f5_irreducible : Irreducible f5 := by
  have hA : A_f5.charpoly = f5 := by
    refine charpoly_eq_of_LU A_f5 f5 f5_monic f5_deg ts_f5 (by decide) Ls_f5 Us_f5
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    intro k
    fin_cases k <;> simp only [f5, eval_mul, eval_pow, eval_add, eval_C, eval_X] <;> decide +kernel
  exact irreducible_of_chain_prime 89 (ZMod.card 89) (by norm_num) f5 f5_monic f5_deg A_f5 hA B_f5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) Binv_f5 (by decide +kernel)

end JonesRec.Ore.Check.DCurv811
