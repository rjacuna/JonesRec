import JonesRec.Recon.LeWindow
import JonesRec.Recon.CoeffLin

/-!
# Fixed-input evaluation of the window, genericity and bound definitions (NOT part of the library build)

`skein/modjones.py` chooses its interpolation window, its point filter and its number of primes from Python mirrors
of Lean definitions.  `skein/test_sharp.py` (`test_window_lean`) runs this file with `lean` and compares every
record with those mirrors:

| Lean | Python (`skein/modjones.py`) |
|---|---|
| `decide (IsKnotWord w)` (`KnotMerge.lean`) | `is_knot_word3` |
| `sA w`, `sB w` (`TL3States.lean`) | `state_circles(w, 3, 'markov', True / False)` |
| `Engine.writhe w` (`Engine/Algorithm.lean`) | `closure_writhe(w, 'markov')` |
| `leLoA`, `leHiA`, `qLo`, `qHi` (`LeWindow.lean`) | `le_window_a`, `le_window_q` |
| `jonesRadius w n`, `jonesRadius w n / 4` (`JonesBound.lean`) | `crude_window_q` |
| `genericOrder n = 3n + 1`, the order in `EngineGeneric` (`Pipeline.lean`) | `lean_generic_K` |
| `Nat.log2 (2 * jonesCoeffBound w n)` (`JonesBound.lean`) | `lean_coeff_bound(w, n, 'crude')` |
| `Nat.log2 (2 * jonesCoeffBoundLin w n)` (`CoeffLin.lean`) | `lean_coeff_bound(w, n, 'lin')` |

The words are 8_5, 8_10 and 8_20 as stored in `out/`, 4_1, the trefoil as the 3-braid `[1, 1, 1, 2]`, `[1, 2, 1, 2]`,
the torus knot T(3,4), the link word `[1, 1, 2]`, the unknot `[1, -1, 1, 2]` (a letter followed by its inverse) and
the empty word; the colours are `n ∈ {0, 1, 2, 5, 9, 19, 69}`.  Window ends of both signs occur (8_5 has
`qLo < 0 < qHi`; the trefoil and T(3,4) have `leHiA < 0`, so `qLo > 0`), and ends that are not multiples of `4`
(the link word: `leLoA = −14`, `leHiA = −2` at `n = 1`), which checks the floor convention of Int `/` against
Python's `//`.  `engineGeneric_iff` ties `genericOrder` to the definition of `EngineGeneric` by `Iff.rfl`.  Like
`Check.lean`, the file is kept out of the library build so that `lake build` stays proofs only.
-/

namespace JonesRec.Recon

/-- The order up to which `EngineGeneric` asks `[k]_A ≠ 0`. -/
def genericOrder (n : ℕ) : ℕ := 3 * n + 1

/-- `EngineGeneric A n` is nonvanishing of `[k]_A` for `1 ≤ k ≤ genericOrder n`, by definition. -/
theorem engineGeneric_iff {K : Type*} [Field K] (A : K) (n : ℕ) :
    EngineGeneric A n ↔ ∀ k, 1 ≤ k → k ≤ genericOrder n → Engine.qint A k ≠ 0 := Iff.rfl

/-- The colours of the records. -/
def sharpColours : List ℕ := [0, 1, 2, 5, 9, 19, 69]

/-- One record: the word, `IsKnotWord`, `sA`, `sB`, the writhe, and per colour `n` the tuple
`(n, leLoA, leHiA, qLo, qHi, jonesRadius, jonesRadius / 4, genericOrder, Nat.log2 (2 * jonesCoeffBound),
Nat.log2 (2 * jonesCoeffBoundLin))`. -/
def sharpRecord (w : List ℤ) :=
  (w, decide (IsKnotWord w), sA w, sB w, Engine.writhe w,
    sharpColours.map fun n => (n, leLoA w n, leHiA w n, qLo w n, qHi w n, jonesRadius w n, jonesRadius w n / 4,
      genericOrder n, Nat.log2 (2 * jonesCoeffBound w n), Nat.log2 (2 * jonesCoeffBoundLin w n)))

end JonesRec.Recon

open JonesRec.Recon

#eval ("8_5", sharpRecord [-1, 2, 2, 2, -1, 2, 2, 2])
#eval ("8_10", sharpRecord [-1, -1, -1, 2, -1, -1, 2, 2])
#eval ("8_20", sharpRecord [1, 1, 1, -2, -1, -1, -1, -2])
#eval ("4_1", sharpRecord [1, -2, 1, -2])
#eval ("3_1", sharpRecord [1, 1, 1, 2])
#eval ("s1s2s1s2", sharpRecord [1, 2, 1, 2])
#eval ("T(3,4)", sharpRecord [1, 2, 1, 2, 1, 2, 1, 2])
#eval ("link", sharpRecord [1, 1, 2])
#eval ("cancel", sharpRecord [1, -1, 1, 2])
#eval ("empty", sharpRecord [])

#print axioms JonesRec.Recon.engineGeneric_iff
