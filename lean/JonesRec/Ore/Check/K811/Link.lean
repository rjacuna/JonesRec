import JonesRec.Ore.Check.K811.Factor
import JonesRec.Ore.Check.K811.LinkData
import JonesRec.Ore.Check.DCurv811

/-!
# The d-curvature certificate is about `R(8_11)`: the link `hM`, and no right factor of order `3, 4, 8, 9`

`JonesRec/Ore/Check/DCurv811.lean` proves that the characteristic polynomial of an explicit `12 × 12` matrix `M` over
`𝔽_89` has no divisor of degree `3, 4, 8, 9`.  Here `M` is shown to be the scaled d-curvature matrix of the cofactor
`R = Rop` of `Â(8_11)` at `q = 2` (`JonesRec/Ore/Check/K811/Factor.lean`): `M = ∏_{i < 11} C0L 89 r 12 (2ⁱ · 19)`
with `r = Rl` the coefficient lists of `R` (`hM`, the hypothesis of `no_rightFactor_of_dcurv`,
`JonesRec/Ore/DCurvGlue.lean`).  The check is split: each factor `C0L 89 Rl 12 (2ⁱ · 19)` equals an explicit matrix
`Csᵢ` (`C0L_00`, …; the kernel reduces the 900-bit coefficients of `R` mod `89`), and the product is taken along the
chain `T k = Cs k · T (k + 1)` of explicit matrices (`chain_00`, …), all by `decide +kernel`.

**Headline.**  `Rop_no_rightFactor`: for `k ∉ subsetSums [(1, 2), (5, 1), (5, 1)]` (so `k = 3, 4, 8, 9` for
`0 < k < 12`), `R` has no right factor of exact order `k` over `ℚ(x)`.
-/

set_option maxRecDepth 100000

namespace JonesRec.Ore.Check.K811

open JonesRec.Ore JonesRec.Ore.DCurv JonesRec.Ore.Check.DCurv811

theorem C0L_00 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (0 : ℕ) * 19) = Cs00 := by
  decide +kernel
theorem C0L_01 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (1 : ℕ) * 19) = Cs01 := by
  decide +kernel
theorem C0L_02 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (2 : ℕ) * 19) = Cs02 := by
  decide +kernel
theorem C0L_03 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (3 : ℕ) * 19) = Cs03 := by
  decide +kernel
theorem C0L_04 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (4 : ℕ) * 19) = Cs04 := by
  decide +kernel
theorem C0L_05 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (5 : ℕ) * 19) = Cs05 := by
  decide +kernel
theorem C0L_06 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (6 : ℕ) * 19) = Cs06 := by
  decide +kernel
theorem C0L_07 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (7 : ℕ) * 19) = Cs07 := by
  decide +kernel
theorem C0L_08 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (8 : ℕ) * 19) = Cs08 := by
  decide +kernel
theorem C0L_09 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (9 : ℕ) * 19) = Cs09 := by
  decide +kernel
theorem C0L_10 : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (10 : ℕ) * 19) = Cs10 := by
  decide +kernel

theorem chain_00 : M = Cs00 * T01 := by decide +kernel
theorem chain_01 : T01 = Cs01 * T02 := by decide +kernel
theorem chain_02 : T02 = Cs02 * T03 := by decide +kernel
theorem chain_03 : T03 = Cs03 * T04 := by decide +kernel
theorem chain_04 : T04 = Cs04 * T05 := by decide +kernel
theorem chain_05 : T05 = Cs05 * T06 := by decide +kernel
theorem chain_06 : T06 = Cs06 * T07 := by decide +kernel
theorem chain_07 : T07 = Cs07 * T08 := by decide +kernel
theorem chain_08 : T08 = Cs08 * T09 := by decide +kernel
theorem chain_09 : T09 = Cs09 * T10 := by decide +kernel
theorem chain_10 : T10 = Cs10 := by decide +kernel

theorem C0L_eq (i : Fin 11) : C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (i : ℕ) * 19) = ![Cs00, Cs01, Cs02, Cs03, Cs04, Cs05, Cs06, Cs07, Cs08, Cs09, Cs10] i := by
  fin_cases i
  · exact C0L_00
  · exact C0L_01
  · exact C0L_02
  · exact C0L_03
  · exact C0L_04
  · exact C0L_05
  · exact C0L_06
  · exact C0L_07
  · exact C0L_08
  · exact C0L_09
  · exact C0L_10

/-- **The link**: `M` is the scaled d-curvature matrix `∏_{i < 11} C₀(2ⁱ · 19)` of `R(8_11)` over `𝔽_89`. -/
theorem hM : M = (List.ofFn fun i : Fin 11 => C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (i : ℕ) * 19)).prod := by
  rw [show (fun i : Fin 11 => C0L 89 Rl 12 (((2 : ℤ) : ZMod 89) ^ (i : ℕ) * 19)) = ![Cs00, Cs01, Cs02, Cs03, Cs04, Cs05, Cs06, Cs07, Cs08, Cs09, Cs10] from funext C0L_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, List.prod_cons,
    List.prod_nil, mul_one]
  rw [← chain_10, ← chain_09, ← chain_08, ← chain_07, ← chain_06, ← chain_05, ← chain_04, ← chain_03, ← chain_02, ← chain_01, ← chain_00]

/-- **`R(8_11)` has no right factor of order `3, 4, 8` or `9`** (any `k` outside the subset sums of the degrees
`(1, 1, 5, 5)` of the factors of `charpoly M`). -/
theorem Rop_no_rightFactor {k : ℕ} (hk : k ∉ subsetSums [(1, 2), (5, 1), (5, 1)]) :
    ∀ Q A : Dg ((2 : ℤ) : ℚ), ExactOrd A k → Rop ≠ Q * A :=
  no_rightFactor_of_dcurv 2 89 (by decide) 11 (by decide) 12 Rl Rop (fun i _ => coeff_Rop i) Rop_exactOrd
    (by decide +kernel) 19 M hM k (no_divisor_of_not_mem hk)

/-- In particular no right factor of order `9`. -/
theorem Rop_no_rightFactor_9 : ∀ Q A : Dg ((2 : ℤ) : ℚ), ExactOrd A 9 → Rop ≠ Q * A :=
  Rop_no_rightFactor (by decide)

end JonesRec.Ore.Check.K811
