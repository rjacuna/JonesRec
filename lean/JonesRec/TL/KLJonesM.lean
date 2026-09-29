import JonesRec.TL.KLJones

/-!
# The Kauffman–Lins coloured Jones invariant of the closure of an `m`-strand braid

`TL/KLJones.lean` defines the Kauffman–Lins value `klJones` of the Markov closure of a 3-braid word, on `3n`
strands.  This file defines the same value for a braid on `m = k + 1` strands, for every `k`, and proves that at
`k = 2` it is the old one.  Letters `±j` (`1 ≤ j ≤ k`) cross cables `j` and `j + 1`, as in the 3-strand code.

* **Strand count.**  `NS n k` is the number of strands of `k + 1` cables of `n` strands, defined by recursion on
  the last cable (`NS n 0 = n`, `NS n (k + 1) = NS n k + n`), so that closing the last cable is `pcIter n` and
  `NS n 2` is definitionally `n + n + n`, the 3-strand code's strand count.  `NS_eq : NS n k = n * (k + 1)`.
* **Words and their permutations.**  `Valid k w` says every letter of `w` is `±j` with `1 ≤ j ≤ k`.
  `letterPermM k l` is the transposition of cables `|l| - 1, |l|` (numbered from `0`), `wordPermM k w` the
  permutation of the whole word, first letter applied first, and `IsKnotWordM k w` says that every cable reaches
  cable `0` under a power of `wordPermM k w`, i.e. the Markov closure has one component.  It is decidable
  (`[1, 2, 3]` on four strands is a knot word, `[1, 3]` is not).
* **The cabled braid.**  `PcM n k i` is the Jones–Wenzl projector `f_n` on cable `i`, `crossM A n k l` the
  `n`-cabled crossing of one letter (a block crossing `Xab`), `cableM A n k w` the cabled braid (first letter
  applied first, as `TLCat.cable`), and `PoutM n k = f_n ⊗ ⋯ ⊗ f_n` the product of the `k + 1` cable projectors.
* **The invariant.**  `klJonesM A n k w = μ_n^{−writhe w} · tr_{NS n k}(PoutM n k · cableM A n k w) / Δ_n` with
  `μ_n = (−1)^n A^{n²+2n}`, the same formula as `klJones`.
* **Three strands.**  For a word with letters `±1, ±2`, `crossM A n 2 l = cross A n l` (`crossM_two`),
  `cableM A n 2 w = cable A n w` (`cableM_two`), `PoutM n 2 = Pout n n` (`PoutM_two`), hence
  `klJonesM A n 2 w = klJones A n w` (`klJonesM_two`).  The hypothesis `Valid 2 w` is part of the statement
  because the two definitions read an out-of-range letter differently: `TLCat.cross` reads every letter with
  `natAbs ≠ 2` as a crossing of cables 1–2, `crossM` puts the letter `3` at strand position `2n`.

Mathlib supplies `Equiv.Perm`, `Equiv.swap` and `List.finRange`; the block crossing `Xab`, the shifted projectors
`fsh`, `Pout` and `wrn_ff` are the project's own TL library.  Headline: `klJonesM_two`; also `NS`, `Valid`,
`wordPermM`, `IsKnotWordM`, `PoutM`, `cableM`, `klJonesM`.
-/

namespace JonesRec
namespace TLC

/-- Strands of `k + 1` cables of `n` strands; recursion on the last cable, so that closing it is `pcIter n`. -/
def NS (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => NS n k + n

theorem NS_eq (n : ℕ) : ∀ k, NS n k = n * (k + 1)
  | 0 => by simp [NS]
  | k + 1 => by rw [NS, NS_eq n k]; ring

example (n : ℕ) : NS n 2 = n + n + n := rfl

/-- A word on `k + 1` strands: every letter `±j` has `1 ≤ j ≤ k`. -/
def Valid (k : ℕ) (w : List ℤ) : Prop := ∀ l ∈ w, 1 ≤ l.natAbs ∧ l.natAbs ≤ k

instance (k : ℕ) : DecidablePred (Valid k) := fun w => by unfold Valid; infer_instance

theorem Valid.tail {k : ℕ} {l : ℤ} {w : List ℤ} (h : Valid k (l :: w)) : Valid k w :=
  fun l' h' => h l' (List.mem_cons_of_mem _ h')

theorem Valid.head {k : ℕ} {l : ℤ} {w : List ℤ} (h : Valid k (l :: w)) : 1 ≤ l.natAbs ∧ l.natAbs ≤ k :=
  h l List.mem_cons_self

/-- The transposition of cables made by one letter `±j`: cables `j - 1` and `j`, numbered from `0` (the identity
on an out-of-range letter). -/
def letterPermM (k : ℕ) (l : ℤ) : Equiv.Perm (Fin (k + 1)) :=
  if h : 1 ≤ l.natAbs ∧ l.natAbs ≤ k then Equiv.swap ⟨l.natAbs - 1, by omega⟩ ⟨l.natAbs, by omega⟩ else 1

/-- The permutation of the cables made by a word, first letter applied first. -/
def wordPermM (k : ℕ) : List ℤ → Equiv.Perm (Fin (k + 1))
  | [] => 1
  | l :: w => wordPermM k w * letterPermM k l

/-- The Markov closure of the `(k + 1)`-braid `w` is a knot: every cable reaches cable `0` under the word's
permutation. -/
def IsKnotWordM (k : ℕ) (w : List ℤ) : Prop := ∀ i : Fin (k + 1), ∃ t, t < k + 1 ∧ (wordPermM k w ^ t) i = 0

instance (k : ℕ) : DecidablePred (IsKnotWordM k) := fun w => by unfold IsKnotWordM; infer_instance

example : IsKnotWordM 2 [1, 2, 1, 2] := by decide
example : ¬ IsKnotWordM 2 [1, 1, 2] := by decide
example : IsKnotWordM 3 [1, 2, 3] := by decide
example : ¬ IsKnotWordM 3 [1, 3] := by decide
example : IsKnotWordM 4 [1, -2, 3, -4] := by decide
example : ¬ IsKnotWordM 4 [1, -2, 3, 4, -3] := by decide

universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-- The Jones–Wenzl projector `f_n` on cable `i` of `k + 1` cables. -/
noncomputable def PcM (n k : ℕ) (i : Fin (k + 1)) : T.End (NS n k) := T.fsh (NS n k) (n * i) n

/-- The `n`-cabled crossing of one letter `±j` on `k + 1` cables: cables `j`, `j + 1`; the sign chooses
`B = A` or `B = A⁻¹`. -/
noncomputable def crossM (A : K) (n k : ℕ) (l : ℤ) : T.End (NS n k) :=
  T.Xab (if 0 < l then A else A⁻¹) (NS n k) (n * (l.natAbs - 1)) n n

/-- The `n`-cabled `(k + 1)`-braid of a word; the first letter is applied first, as `TLCat.cable`. -/
noncomputable def cableM (A : K) (n k : ℕ) : List ℤ → T.End (NS n k)
  | [] => 1
  | l :: w => cableM A n k w * T.crossM A n k l

/-- The product of the projectors on a list of cables. -/
noncomputable def prodPcM (n k : ℕ) (L : List (Fin (k + 1))) : T.End (NS n k) := (L.map (T.PcM n k)).prod

/-- All the cable projectors: `f_n ⊗ ⋯ ⊗ f_n` on `k + 1` cables. -/
noncomputable def PoutM (n k : ℕ) : T.End (NS n k) := T.prodPcM n k (List.finRange (k + 1))

/-- **The Kauffman–Lins coloured Jones invariant** of the Markov closure of the `(k + 1)`-braid `w`, colour `n`:
`⟨closure of the n-cable of w, f_n on each cable⟩ / Δ_n`, framing-corrected by `μ_n^{−writhe}`. -/
noncomputable def klJonesM (A : K) (n k : ℕ) (w : List ℤ) : K :=
  ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) * T.tr (NS n k) (T.PoutM n k * T.cableM A n k w)
    / JW.Δ T.δ n

/-! ### Three strands: the new definition is the old one -/

theorem crossM_two (A : K) (n : ℕ) (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ 2) :
    T.crossM A n 2 l = T.cross A n l := by
  unfold crossM TLCat.cross
  rcases (show l.natAbs = 1 ∨ l.natAbs = 2 by omega) with h | h <;> simp [h, NS]

theorem cableM_two (A : K) (n : ℕ) : ∀ w, Valid 2 w → T.cableM A n 2 w = T.cable A n w
  | [], _ => rfl
  | l :: w, hv => by
    rw [cableM, TLCat.cable, cableM_two A n w hv.tail, T.crossM_two A n l hv.head]
    rfl

theorem PoutM_two (n : ℕ) : T.PoutM n 2 = T.Pout n n := by
  have e : T.Pout n n = T.fsh (n + n + n) 0 n * (T.fsh (n + n + n) n n * T.fsh (n + n + n) (n + n) n) := by
    rw [TLCat.Pout, T.wrn_ff _ _ _ _ le_rfl, TLCat.ff, T.f_eq_fsh_zero, mul_assoc]
  rw [e]
  simp [PoutM, prodPcM, List.finRange_succ, PcM, NS, show n * 2 = n + n by omega]
  exact congrArg _ (congrArg _ (mul_one _))

/-- **Three strands.**  For a word with letters `±1, ±2`, the `m`-strand Kauffman–Lins value at `m = 3` is the
3-strand one, `klJones`, so `jones_eq_klJones_of_qint` (engine = Kauffman–Lins) applies to it unchanged. -/
theorem klJonesM_two (A : K) (n : ℕ) (w : List ℤ) (hv : Valid 2 w) :
    T.klJonesM A n 2 w = T.klJones A n w := by
  simp only [klJonesM, TLCat.klJones, T.cableM_two A n w hv, T.PoutM_two]
  rfl

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.PoutM_two
#print axioms JonesRec.TLC.TLCat.klJonesM_two
