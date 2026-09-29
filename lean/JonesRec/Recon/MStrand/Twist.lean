import JonesRec.TL.KLJonesM
import JonesRec.Recon.Twist

/-!
# The sign twist of the `m`-strand Kauffman–Lins invariant

`Recon/Twist.lean` builds the sign twist `T.twist hT` of a Temperley–Lieb category (loop value `-δ`, the same homs,
`cup' = (-1)^i cup`, `cap' = -(-1)^i cap`, `tr'_N = (-1)^N tr_N`) and computes the 3-strand Kauffman–Lins value of
the twist at `I·A` (`I² = -1`): `twist_klJones`.  This file does the same for the Markov closure of a braid on
`m = k + 1` strands (`TL/KLJonesM.lean`), for every `k`.

**Headlines** (namespace `JonesRec.TLC.TLCat`).
* `twist_PcM`, `twist_prodPcM`, `twist_PoutM`: the cable projectors are unchanged (they are shifted Jones–Wenzl
  projectors, `twist_fsh`).
* `twist_crossM`: a cabled letter at `I·A` is `I^{±n²}` times the letter at `A` (the block crossing `Xab` on `n × n`
  strands, `twist_Xab`; a negative letter uses `(I A)⁻¹ = (−I) A⁻¹`), and `twist_cableM`: the cabled word picks up
  `I^{n²·writhe w}`.
* `twist_klJonesM`: for `I * I = -1`,
  `(T.twist hT).klJonesM (I * A) n k w = I ^ (-(2 n · writhe w)) * (-1)^(n k) * T.klJonesM A n k w`.
* `twist_klJonesM_eq`: the same phase as one sign, `(-1)^(n · (writhe w + k))` (an integer power of `-1`).

**The phase.**  The framing factor `((-1)^n (IA)^{n²+2n})^{−writhe}` contributes `I^{−(n²+2n)·writhe}` and the
cabled word `I^{n²·writhe}`, together `I^{−2n·writhe} = (−1)^{n·writhe}`.  The trace runs over
`NS n k = n (k + 1)` strands and gives `(−1)^{n(k+1)}`; the normalisation `Δ_n(−δ) = (−1)^n Δ_n` (`Δ_neg`) takes one
`(−1)^n` back, leaving `(−1)^{nk}`.  At `k = 2` this is `1` and the phase is `twist_klJones`'s `I^{−2n·writhe}`.  For
a knot word the phase is `1` (`twist_klJonesM_of_knot` in `Recon/MStrand/Parity.lean`): the permutation of a knot
word is an `m`-cycle, so `writhe w + k` is even.

**Sources.**  `twist`, `twist_fsh`, `twist_Xab`, `Δ_neg`, `Engine.writhe_cons` are from `Recon/Twist.lean`; `NS`,
`PcM`, `crossM`, `cableM`, `prodPcM`, `PoutM`, `klJonesM` from `TL/KLJonesM.lean`; Mathlib supplies the sign
arithmetic (`zpow_add₀`, `zpow_mul`, `zpow_natCast`).
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K) (hT : OddZero T)

/-- The projector on one cable is unchanged by the twist. -/
theorem twist_PcM (n k : ℕ) (i : Fin (k + 1)) : ((T.twist hT).PcM n k i : T.End (NS n k)) = T.PcM n k i :=
  T.twist_fsh hT _ _ _

theorem twist_prodPcM (n k : ℕ) : ∀ L : List (Fin (k + 1)),
    ((T.twist hT).prodPcM n k L : T.End (NS n k)) = T.prodPcM n k L
  | [] => rfl
  | i :: L => by
    show (T.twist hT).PcM n k i * (T.twist hT).prodPcM n k L = T.PcM n k i * T.prodPcM n k L
    rw [twist_prodPcM n k L, twist_PcM]
    rfl

/-- The product of all the cable projectors is unchanged by the twist. -/
theorem twist_PoutM (n k : ℕ) : ((T.twist hT).PoutM n k : T.End (NS n k)) = T.PoutM n k :=
  T.twist_prodPcM hT n k _

/-- The sign of a letter as a power of `I`: a cabled letter at `I·A` is `I^{±n²}` times the letter at `A`. -/
theorem twist_crossM {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) (l : ℤ) :
    ((T.twist hT).crossM (I * A) n k l : T.End (NS n k)) =
      (I ^ (if 0 < l then (1 : ℤ) else -1)) ^ (n * n) • T.crossM A n k l := by
  have hIi : I⁻¹ = -I := inv_eq_of_mul_eq_one_right (by linear_combination -hI)
  unfold crossM
  by_cases hl : 0 < l
  · simp only [hl, if_true, zpow_one]
    exact twist_Xab T hT hI A _ _ _ _
  · simp only [hl, if_false, zpow_neg, zpow_one]
    rw [show (I * A)⁻¹ = (-I) * A⁻¹ by rw [mul_inv, hIi], hIi]
    exact twist_Xab T hT (c := -I) (by linear_combination hI) A⁻¹ _ _ _ _

/-- The cabled `(k + 1)`-braid picks up `I^{n²·writhe w}`. -/
theorem twist_cableM {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) : ∀ w,
    ((T.twist hT).cableM (I * A) n k w : T.End (NS n k)) =
      (I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w)) • T.cableM A n k w
  | [] => by simp only [Engine.writhe, List.map_nil, List.sum_nil, mul_zero, zpow_zero, one_smul]; rfl
  | l :: w => by
    have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
    show (T.twist hT).cableM (I * A) n k w * (T.twist hT).crossM (I * A) n k l = _
    rw [twist_cableM hI A n k w]
    show T.comp ((I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w)) • T.cableM A n k w)
      ((T.twist hT).crossM (I * A) n k l) = _
    rw [twist_crossM T hT hI, T.comp_smul_left, T.comp_smul_right, smul_smul, Engine.writhe_cons,
      ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hI0]
    congr 2
    push_cast; ring

/-- **The `m`-strand Kauffman–Lins invariant of the twist at `I·A`.**  The phase is `I^{−2n·writhe}` from the
framing and the crossings, and `(−1)^{nk}` from the trace over `n (k + 1)` strands divided by `Δ_n`. -/
theorem twist_klJonesM {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) (w : List ℤ) :
    (T.twist hT).klJonesM (I * A) n k w =
      I ^ (-(2 * (n : ℤ) * Engine.writhe w)) * (-1) ^ (n * k) * T.klJonesM A n k w := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  unfold klJonesM
  rw [twist_δ, Δ_neg, twist_PoutM]
  show ((-1) ^ n * (I * A) ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
      (((-1 : K) ^ (NS n k)) • T.tr (NS n k)) (T.comp (T.PoutM n k) ((T.twist hT).cableM (I * A) n k w)) /
      ((-1) ^ n * JW.Δ T.δ n) = _
  rw [twist_cableM T hT hI, T.comp_smul_right, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_pow]
  have hs : ((-1 : K) ^ n) * (-1) ^ n = 1 := neg_one_pow_mul_self n
  have hs0 : ((-1 : K) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hF : ((-1 : K) ^ n * (I ^ (n ^ 2 + 2 * n) * A ^ (n ^ 2 + 2 * n))) ^ (-Engine.writhe w) =
      I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -Engine.writhe w) * ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) := by
    rw [mul_left_comm, mul_zpow, ← zpow_natCast I, ← zpow_mul]
  have hexp : I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -Engine.writhe w) * I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w) =
      I ^ (-(2 * (n : ℤ) * Engine.writhe w)) := by
    rw [← zpow_add₀ hI0]; congr 1; push_cast; ring
  have hN : ((-1 : K) ^ (NS n k)) = (-1) ^ (n * k) * (-1) ^ n := by
    rw [NS_eq, ← pow_add]; congr 1
  have key : ∀ X Y D : K, X * ((-1) ^ (NS n k) * Y) / ((-1) ^ n * D) = (-1) ^ (n * k) * (X * Y / D) := by
    intro X Y D
    rw [hN, show X * ((-1) ^ (n * k) * (-1) ^ n * Y) = ((-1) ^ (n * k) * (X * Y)) * (-1) ^ n by ring,
      mul_comm ((-1 : K) ^ n) D, mul_div_mul_right _ _ hs0, mul_div_assoc]
  rw [hF, key, T.mul_def, ← hexp]
  ring

/-- **The phase as one sign**: `(T.twist hT).klJonesM (I·A) = (−1)^{n (writhe w + k)} · T.klJonesM A`. -/
theorem twist_klJonesM_eq {I : K} (hI : I * I = -1) (A : K) (n k : ℕ) (w : List ℤ) :
    (T.twist hT).klJonesM (I * A) n k w =
      (-1 : K) ^ ((n : ℤ) * (Engine.writhe w + k)) * T.klJonesM A n k w := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  have hI2 : I ^ (2 : ℤ) = -1 := by rw [zpow_two, hI]
  rw [twist_klJonesM T hT hI]
  congr 1
  have h1 : I ^ (-(2 * (n : ℤ) * Engine.writhe w)) = (-1 : K) ^ (-((n : ℤ) * Engine.writhe w)) := by
    rw [show -(2 * (n : ℤ) * Engine.writhe w) = 2 * (-((n : ℤ) * Engine.writhe w)) by ring, zpow_mul, hI2]
  have hm1 : (-1 : K) ≠ 0 := by norm_num
  rw [h1, ← zpow_natCast (-1 : K) (n * k), ← zpow_add₀ hm1, show ((n : ℤ) * (Engine.writhe w + k)) =
    (-((n : ℤ) * Engine.writhe w) + ((n * k : ℕ) : ℤ)) + 2 * ((n : ℤ) * Engine.writhe w) by push_cast; ring,
    zpow_add₀ hm1 _ (2 * _), zpow_mul]
  norm_num

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.twist_PoutM
#print axioms JonesRec.TLC.TLCat.twist_cableM
#print axioms JonesRec.TLC.TLCat.twist_klJonesM
#print axioms JonesRec.TLC.TLCat.twist_klJonesM_eq
