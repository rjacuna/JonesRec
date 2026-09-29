import JonesRec.Recon.Le.BandP
import JonesRec.Recon.Le.WindowM
import JonesRec.Recon.Plat.QVariable

/-!
# Le's centred window for a plat knot, in the variable `q`

`Recon/Le/WindowM.lean` turns Le's `A`-window of a Markov closure into a `q`-window.  This file does the same for a
plat knot `P` on `2b` strands with any non-crossing cup and cap pairings: the window is computed from `leHiP`,
`leLoP` (`Recon/Le/BandP.lean`) as `qLoM`, `qHiM` are from `leHiM`, `leLoM`, and the polynomial is `jonesQP P n`
(`Recon/Plat/QVariable.lean`), which is defined for every plat and is the `q`-form of `jonesPolyP P n` under the
plat parity `PlatParity P` (`Recon/Plat/Twist.lean`).

**Definitions** (namespace `JonesRec.Recon.Le`; `w = P.word`, `wr = platWrithe P`, `platSA P`, `platSB P` the
circles of the all-A / all-B state of the plat closure, `Recon/Le/StatesP.lean`, all computable).
* `leHiP P n = |w| n² + 2n (platSA P − 1) − wr (n² + 2n)`, `leLoP P n = −|w| n² − 2n (platSB P − 1) − wr (n² + 2n)`:
  the `A`-window (`Recon/Le/BandP.lean`).
* `qLoP P n = −⌊leHiP P n / 4⌋`, `qHiP P n = ⌊−leLoP P n / 4⌋`: the `q`-window, i.e. `[⌈−hi/4⌉, ⌊−lo/4⌋]`
  (Int `/` by `4` is floor division, as Python's `//`).

**Headlines.**
* `jonesQP_supportedIn_le`: for a plat knot (`IsPlatKnot P`) with the plat parity (`PlatParity P`), `jonesQP P n`
  has its exponents in `[qLoP P n, qHiP P n]`.
* `qLoP_ofBraid`, `qHiP_ofBraid`: on the nested plat of a word on `k + 1` strands (`Valid k w`) the window is the
  Markov one, `qLoM k w n`, `qHiM k w n`.

**The mathematics.**  `jonesPolyP_supportedIn_le` (`Recon/Le/BandP.lean`) puts the exponents of `jonesPolyP P n` in
`[leLoP P n, leHiP P n]`, for every plat.  For a plat knot with the plat parity, `A`-exponent `e` becomes
`q`-exponent `−e/4`, and `jonesQP_supportedIn_of` (`Recon/Plat/QVariable.lean`) turns the `A`-band into the `q`-band
`[−⌊hi/4⌋, ⌊−lo/4⌋]`, which is `[qLoP P n, qHiP P n]` by definition.  The nested-plat comparison is
`leHiP_ofBraid`, `leLoP_ofBraid` (`Recon/Le/BandP.lean`).

**Sources.**  From this project: `leHiP`, `leLoP`, `jonesPolyP_supportedIn_le`, `leHiP_ofBraid`, `leLoP_ofBraid`
(`Recon/Le/BandP.lean`), `jonesQP`, `jonesQP_supportedIn_of` (`Recon/Plat/QVariable.lean`), `PlatParity`
(`Recon/Plat/Twist.lean`), `qLoM`, `qHiM` (`Recon/Le/WindowM.lean`).

**Scope.**  Plat knots with the plat parity only: `PlatParity P` is a decidable hypothesis, checked per plat; that
every plat knot satisfies it is not proved here.  The pipeline soundness theorem on this window is
`pipeline_sound_q_leP` (`Recon/Plat/QSound.lean`).
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC JonesRec.Recon LaurentPolynomial JonesRec.Engine.Plat

/-- The bottom of Le's `q`-window of a plat: `−⌊leHiP P n / 4⌋ = ⌈−leHiP P n / 4⌉`. -/
def qLoP (P : Engine.Plat) (n : ℕ) : ℤ := -(leHiP P n / 4)

/-- The top of Le's `q`-window of a plat: `⌊−leLoP P n / 4⌋`. -/
def qHiP (P : Engine.Plat) (n : ℕ) : ℤ := (-leLoP P n) / 4

/-- **Le's `q`-window, plats.**  For a plat knot with the plat parity, the exponents of `jonesQP P n` lie in
`[qLoP P n, qHiP P n]`. -/
theorem jonesQP_supportedIn_le (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) :
    SupportedIn (jonesQP P n) (qLoP P n) (qHiP P n) :=
  jonesQP_supportedIn_of hP hpar (jonesPolyP_supportedIn_le P hP.1 n)

/-- On a nested plat the bottom of the `q`-window is the Markov one. -/
theorem qLoP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    qLoP (Engine.Plat.ofBraid (k + 1) w) n = qLoM k w n := by
  rw [qLoP, qLoM, leHiP_ofBraid k w hv]

/-- On a nested plat the top of the `q`-window is the Markov one. -/
theorem qHiP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (n : ℕ) :
    qHiP (Engine.Plat.ofBraid (k + 1) w) n = qHiM k w n := by
  rw [qHiP, qHiM, leLoP_ofBraid k w hv]

-- `4_1` as a 4-plat: at `n = 1` the `q`-window is `[-2, 2]`, at `n = 2` it is `[-6, 6]`.
example : qLoP ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ 1 = -2 ∧
    qHiP ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ 1 = 2 ∧
    qLoP ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ 2 = -6 ∧
    qHiP ⟨2, [2, 2, -1, 2], [(1, 2), (3, 4)], [(1, 2), (3, 4)]⟩ 2 = 6 := by decide

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.jonesQP_supportedIn_le
#print axioms JonesRec.Recon.Le.qLoP_ofBraid
#print axioms JonesRec.Recon.Le.qHiP_ofBraid
