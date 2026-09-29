import JonesRec.Recon.MStrand.Cut
import JonesRec.Recon.BaseChange

/-!
# Base change of the `m`-strand cabled braid and its cut

`Recon/BaseChange.lean` mirrors the 3-strand cabled braid and its cut over a commutative ring `R` (`cableR`,
`cutR`) and proves that a ring homomorphism `φ : R →+* K` with `φ d = δ` carries the mirror onto the computation in
the matching model `matchCat δ`.  This file does the same for `m = k + 1` cables, with the stacking `compR`, the
block crossing `XabR` and the partial closure `pcIterR` of that file reused unchanged.

* **Mirror.**  `crossRM d u n k l` is the `n`-cabled crossing of one letter on `NS n k` strands (`XabR` at position
  `n (|l| − 1)`), `cableRM d u n k w` the cabled braid, first letter first, and `cutRM d n k` closes the last `k`
  cables, `pcIterR n` per cable: the same recursions as `crossM`, `cableM` and `cutM`.
* **Transport.**  `bc φ (crossRM d u n k l) = crossM A n k l`, `bc φ (cableRM d u n k w) = cableM A n k w` and
  `bc φ (cutRM d n k Z) = cutM n k (bc φ Z)` in `matchCat δ`, at `A = φ u` (`bc_crossRM`, `bc_cableRM`,
  `bc_cutRM`).
* **Three strands.**  On a word with letters `±1, ±2` the mirrors at `k = 2` are the 3-strand ones:
  `cableRM d u n 2 w = cableR d u n w` (`cableRM_two`) and `cutRM d n 2 = cutR d n` (`cutRM_two`, by definition,
  since `NS n 2` is `n + n + n`).  `Valid 2 w` is needed for the first: `crossR` reads every letter with
  `natAbs ≠ 2` as a crossing at position `0`, `crossRM` puts the letter `3` at position `2n`.

Mathlib supplies `Finsupp`; the mirror (`compR`, `XabR`, `pcIterR`, `bc_compR'`, `bc_XabR`, `bc_pcIterR`,
`map_units_inv`) is the project's own, from `BaseChange.lean`.  Headlines: `bc_cableRM`, `bc_cutRM`; also
`cableRM`, `cutRM`, `cableRM_two`, `cutRM_two`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match

/-! ### The mirror over a commutative ring -/
section Mirror
variable {R : Type*} [CommRing R] (d : R)

/-- The `n`-cabled crossing of one letter on `k + 1` cables, over `R`, mirroring `TLCat.crossM`. -/
noncomputable def crossRM (u : Rˣ) (n k : ℕ) (l : ℤ) : NCDiag (NS n k) (NS n k) →₀ R :=
  XabR d (↑(if 0 < l then u else u⁻¹)) (↑(if 0 < l then u⁻¹ else u)) (NS n k) (n * (l.natAbs - 1)) n n

/-- The `n`-cabled `(k + 1)`-braid of a word over `R`, mirroring `TLCat.cableM`. -/
noncomputable def cableRM (u : Rˣ) (n k : ℕ) : List ℤ → (NCDiag (NS n k) (NS n k) →₀ R)
  | [] => oneR _
  | l :: w => compR d (cableRM u n k w) (crossRM d u n k l)

/-- Close the last `k` cables, over `R`, mirroring `cutM`. -/
noncomputable def cutRM (n : ℕ) : ∀ k, (NCDiag (NS n k) (NS n k) →₀ R) → (NCDiag n n →₀ R)
  | 0, Z => Z
  | k + 1, Z => cutRM n k (pcIterR d (m := NS n k) n Z)

theorem crossRM_two (u : Rˣ) (n : ℕ) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ 2) :
    crossRM d u n 2 l = crossR d u n l := by
  have e : n * (l.natAbs - 1) = if l.natAbs = 2 then n else 0 := by
    rcases (show l.natAbs = 1 ∨ l.natAbs = 2 by omega) with h | h <;> simp [h]
  unfold crossRM crossR
  rw [e]
  rfl

theorem cableRM_two (u : Rˣ) (n : ℕ) : ∀ w, Valid 2 w → cableRM d u n 2 w = cableR d u n w
  | [], _ => rfl
  | l :: w, hv => by
    rw [cableRM, cableR, cableRM_two u n w hv.tail, crossRM_two d u n l hv.head]
    rfl

theorem cutRM_two (n : ℕ) (Z : NCDiag (NS n 2) (NS n 2) →₀ R) : cutRM d n 2 Z = cutR d n Z := rfl

end Mirror

section BC
variable {R : Type*} [CommRing R] {K : Type*} [Field K] (φ : R →+* K) (d : R) (δ : K) (hd : φ d = δ)
include hd

theorem bc_crossRM (u : Rˣ) (n k : ℕ) (l : ℤ) :
    bc φ (crossRM d u n k l) = (matchCat δ).crossM (φ ↑u) n k l := by
  unfold crossRM crossM
  by_cases hl : 0 < l
  · simp only [hl, if_true]; exact bc_XabR φ d δ hd u _ _ _ _
  · simp only [hl, if_false]
    rw [show (↑u : R) = ↑(u⁻¹)⁻¹ by simp, bc_XabR φ d δ hd u⁻¹, map_units_inv, inv_inv]

theorem bc_cableRM (u : Rˣ) (n k : ℕ) : ∀ w,
    bc φ (cableRM d u n k w) = (matchCat δ).cableM (φ ↑u) n k w
  | [] => bc_oneR φ δ _
  | l :: w => by rw [cableRM, bc_compR' φ d δ hd, bc_cableRM u n k w, bc_crossRM φ d δ hd]; rfl

theorem bc_cutRM (n : ℕ) : ∀ k (Z : NCDiag (NS n k) (NS n k) →₀ R),
    bc φ (cutRM d n k Z) = cutM (matchCat δ) n k (bc φ Z)
  | 0, Z => rfl
  | k + 1, Z => by rw [cutRM, bc_cutRM n k, bc_pcIterR φ d δ hd]; rfl

end BC

end JonesRec.Recon

#print axioms JonesRec.Recon.bc_cableRM
#print axioms JonesRec.Recon.bc_cutRM
#print axioms JonesRec.Recon.cableRM_two
