import JonesRec.Recon.MStrand.BaseChange
import JonesRec.Recon.Integrality

/-!
# Integrality of the Kauffman–Lins coloured Jones value of an `m`-strand braid knot

`Recon/Integrality.lean` proves that the coloured Jones value of a 3-braid knot word is one integral Laurent
polynomial `jonesPoly w n ∈ ℤ[A, A⁻¹]`, evaluated.  This file proves the same for the Markov closure of a braid on
`m = k + 1` strands, for every `k`, about the Kauffman–Lins definition `klJonesM` itself (no engine), in the matching
model `matchCat δ`, `δ = −(A² + A⁻²)`.

* **The polynomial.**  `jonesPolyM k w n = frameZ n w · (cutRM δZ n k (cableRM δZ unitT n k w))(id)`: the framing
  times the identity coefficient of the cut cabled braid, computed over `ℤ[A, A⁻¹]`, the same recipe as
  `jonesPoly` with `m` cables.
* **Integrality** (`klJonesM_eq_eval`).  For a knot word on `k + 1` strands, at every `A ≠ 0` of every field with
  `[j] ≠ 0` for `1 ≤ j ≤ n + 2`, `klJonesM A n k w` in `matchCat δ` is the evaluation of `jonesPolyM k w n` at
  `A`.  The genericity is what the definition divides by: the projector `f_n` needs `Δ_0, …, Δ_{n−1} ≠ 0`, the
  normalisation `Δ_n ≠ 0`, the augmentation `δ = Δ_1 ≠ 0`.  Proof: merge and cut (`tr_PoutM_cable`, with the
  augmentation `idCoeff` of `MatchAug.lean`), then base change (`bc_cableRM`, `bc_cutRM`, `idCoeff_bc`) and
  `eval_frameZ`.
* **Three strands** (`jonesPolyM_two`).  For a word with letters `±1, ±2`, `jonesPolyM 2 w n = jonesPoly w n`,
  from `cableRM_two` (by induction on the word) and `cutRM_two`.  The hypothesis `Valid 2 w` is part of the
  statement because the two mirrors read an out-of-range letter differently: `cableRM` puts the letter `3` at
  strand position `2n`, `cableR` reads it as the crossing of cables 1–2, at position `0`.

Mathlib supplies `LaurentPolynomial` and `eval₂`; the matching model, its augmentation and the base change are the
project's own.  Headline: `klJonesM_eq_eval`; also `jonesPolyM`, `jonesPolyM_two`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial

/-- **The coloured Jones Laurent polynomial of an `m`-strand braid knot word** (`m = k + 1`): the framing times the
identity coefficient of the (1,1)-tangle of the cabled braid, computed over `ℤ[A, A⁻¹]`. -/
noncomputable def jonesPolyM (k : ℕ) (w : List ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  ↑(frameZ n w) * (cutRM δZ n k (cableRM δZ unitT n k w)) (did admissible_nc n)

variable {K : Type*} [Field K]

/-- **Integrality, `m = k + 1` strands.** For a knot word on `k + 1` strands, the Kauffman–Lins value at every
point `A ≠ 0` of every field with `[j] ≠ 0` for `1 ≤ j ≤ n + 2` is the evaluation of one integral Laurent
polynomial. -/
theorem klJonesM_eq_eval (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    (A : K) (hA : A ≠ 0) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    (matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyM k w n) := by
  set φ := eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  set δ : K := -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) with hδdef
  have hd : φ δZ = δ := eval_δZ A hA
  have hu : φ ↑unitT = A := eval_unitT A hA
  have hδ0 : δ ≠ 0 := δ_ne_of_qint A rfl (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA (δ := δ) rfl n (fun j h1 h2 => hq j h1 (by omega))
  have hGood : JW.Good ((matchCat δ).tl n) n := fun j hj => hΔ j hj.le
  have hx := cutM_mem_A (matchCat δ) n k (cableM_mem_A (matchCat δ) A n k w)
  unfold klJonesM
  rw [tr_PoutM_cable (matchCat δ) hδ0 A hA rfl n k hGood (fun j hj => hΔ j hj.le) w hv hw
    (sub_idCoeff_mem_I δ n hx)]
  have hΔn : JW.Δ (matchCat δ).δ n ≠ 0 := hΔ n le_rfl
  rw [mul_div_assoc, mul_div_cancel_right₀ _ hΔn]
  have hc : (matchCat δ).cableM A n k w = bc φ (cableRM δZ unitT n k w) := by
    rw [bc_cableRM φ δZ δ hd, hu]
  rw [hc, ← bc_cutRM φ δZ δ hd, idCoeff_bc, jonesPolyM, map_mul, eval_frameZ]

/-- **Three strands.** For a word with letters `±1, ±2`, the `m`-strand polynomial at `m = 3` is the 3-strand
one. -/
theorem jonesPolyM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : jonesPolyM 2 w n = jonesPoly w n := by
  rw [jonesPolyM, jonesPoly, cutRM_two, cableRM_two δZ unitT n w hv]

end JonesRec.Recon

#print axioms JonesRec.Recon.klJonesM_eq_eval
#print axioms JonesRec.Recon.jonesPolyM_two
