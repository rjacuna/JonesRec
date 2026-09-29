import JonesRec.Recon.Le.WindowM
import JonesRec.Recon.CoeffLinM

/-!
# Fixed-input evaluation of the `m`-strand window, genericity and bound definitions (NOT part of the library build)

The `m`-strand analogue of `CheckSharp.lean`.  For a braid on `m = k + 1` strands, `skein/modjones.py` chooses its
interpolation window, its point filter and its number of primes from Python mirrors of Lean definitions.
`skein/test_mstrand.py` (`test_window_lean`) runs this file with `lean` and compares every record with those mirrors:

| Lean | Python (`skein/modjones.py`) |
|---|---|
| `decide (Valid k w)` (`TL/KLJonesM.lean`) | letters in `1..m-1` (`markov_to_plat` refuses the others) |
| `decide (IsKnotWordM k w)` (`TL/KLJonesM.lean`) | `is_knot_word_m(w, m)` (which also asks `Valid`) |
| `sAM k w`, `sBM k w` (`Recon/Le/StatesM.lean`) | `sAM(w, m)`, `sBM(w, m)`, and `sAM_plat` on the nested `2m`-plat |
| `Engine.writhe w` (`Engine/Algorithm.lean`) | `closure_writhe(w, 'markov')`, `plat_writhe_general` on the nested plat |
| `leLoM`, `leHiM` (`Recon/Le/BandM.lean`), `qLoM`, `qHiM` (`Recon/Le/WindowM.lean`) | `le_window_m`, `le_window_q` |
| `jonesRadiusM k w n` (`Recon/MStrand/Bound.lean`) | `crude_window_q(w, n, m)` |
| `platGenOrder (k + 1) n`, the order in `EngineGenericP` (`Engine/Plat/Algorithm.lean`) | `lean_generic_K(n, m)`; `generic_K(n + 1, closure_bridges('markov', m))` is at least it |
| `Nat.log2 (2 * jonesCoeffBoundCrudeM k w n)` (`Recon/MStrand/Bound.lean`) | `lean_coeff_bound(w, n, 'crude', m)` |
| `Nat.log2 (2 * jonesCoeffBoundLinM k w n)` (`Recon/CoeffLinM.lean`) | `lean_coeff_bound(w, n, 'lin', m)` |

The words are the trefoil as the 2-braid `[1, 1, 1]`, 4_1 as the 3-braid `[1, -2, 1, -2]`, 8_5 as stored in `out/`,
the KnotInfo braid words of 6_1 (4 strands), 8_1 (5 strands) and 10_1 (6 strands), the unknot as the empty word on
one strand, the link word `[1, 1, 2, -3]` on 4 strands (two components), the unknot `[1, -1, 1, 2, 3]` on 4 strands
(a letter followed by its inverse), and `[1, 4]` on 4 strands (a letter out of range: only `Valid` and `IsKnotWordM`
are compared there); the colours are `n ∈ {0, 1, 2, 5, 9, 19}`.  Window ends of both signs occur, and ends that are
not multiples of `4`, which checks the floor convention of Int `/` against Python's `//`.  `engineGenericP_iff` ties
`platGenOrder` to the definition of `EngineGenericP` by `Iff.rfl`.  Like `CheckSharp.lean`, the file is kept out of
the library build so that `lake build` stays proofs only.
-/

namespace JonesRec.Recon.Le

open JonesRec.TLC JonesRec.Engine.Plat

/-- `EngineGenericP A b n` is nonvanishing of `[j]_A` for `1 ≤ j ≤ platGenOrder b n`, by definition. -/
theorem engineGenericP_iff {K : Type*} [Field K] (A : K) (b n : ℕ) :
    EngineGenericP A b n ↔ ∀ j, 1 ≤ j → j ≤ platGenOrder b n → Engine.qint A j ≠ 0 := Iff.rfl

/-- The colours of the records. -/
def mstrandColours : List ℕ := [0, 1, 2, 5, 9, 19]

/-- One record for the word `w` on `k + 1` strands: `k`, the word, `Valid`, `IsKnotWordM`, `sAM`, `sBM`, the writhe,
and per colour `n` the tuple `(n, leLoM, leHiM, qLoM, qHiM, jonesRadiusM, platGenOrder (k + 1) n,
Nat.log2 (2 * jonesCoeffBoundCrudeM), Nat.log2 (2 * jonesCoeffBoundLinM))`. -/
def mstrandRecord (k : ℕ) (w : List ℤ) :=
  (k, w, decide (Valid k w), decide (IsKnotWordM k w), sAM k w, sBM k w, Engine.writhe w,
    mstrandColours.map fun n => (n, leLoM k w n, leHiM k w n, qLoM k w n, qHiM k w n, jonesRadiusM k w n,
      platGenOrder (k + 1) n, Nat.log2 (2 * jonesCoeffBoundCrudeM k w n), Nat.log2 (2 * jonesCoeffBoundLinM k w n)))

end JonesRec.Recon.Le

open JonesRec.Recon.Le

#eval ("3_1", mstrandRecord 1 [1, 1, 1])
#eval ("4_1", mstrandRecord 2 [1, -2, 1, -2])
#eval ("8_5", mstrandRecord 2 [-1, 2, 2, 2, -1, 2, 2, 2])
#eval ("6_1", mstrandRecord 3 [1, 1, 2, -1, -3, 2, -3])
#eval ("8_1", mstrandRecord 4 [1, 1, 2, -1, 2, 3, -2, -4, 3, -4])
#eval ("10_1", mstrandRecord 5 [1, 1, 2, -1, 2, 3, -2, 3, 4, -3, -5, 4, -5])
#eval ("unknot1", mstrandRecord 0 [])
#eval ("link", mstrandRecord 3 [1, 1, 2, -3])
#eval ("cancel", mstrandRecord 3 [1, -1, 1, 2, 3])
#eval ("badletter", mstrandRecord 3 [1, 4])

#print axioms JonesRec.Recon.Le.engineGenericP_iff
