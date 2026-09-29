import JonesRec.Recon.LeCable
import JonesRec.Recon.QSound

/-!
# Le's centred window, and the pipeline certified on it

`skein/modjones.py` interpolates the engine's values on a window of `q`-exponents, `q = A⁻⁴`.  Its default window
for a 3-braid knot word is Le's degree bound with its centre (`le_window_a`, `le_window_q`); this file defines that
window as computable functions of the word, proves that `jonesPoly w n` and `jonesQ w n` lie in it, and states the
pipeline soundness theorem of `QSound.lean` on it.

**Definitions** (namespace `JonesRec.Recon`; `k = |w|`, `wr = Engine.writhe w`, `sA w`, `sB w` the circle counts of
the Markov closure of the all-A / all-B smoothing of `w`, `TL3States.lean`).
* `leHiA w n = k n² + 2n (sA w − 1) − wr (n² + 2n)`, `leLoA w n = −k n² − 2n (sB w − 1) − wr (n² + 2n)`: the
  `A`-window.
* `qLo w n = −⌊leHiA w n / 4⌋`, `qHi w n = ⌊−leLoA w n / 4⌋`: the `q`-window, i.e. `[⌈−hi/4⌉, ⌊−lo/4⌋]` (Int `/`
  by `4` is floor division, as Python's `//`).

**Headlines.**
* `jonesPoly_supportedIn_le`: `jonesPoly w n` has its exponents in `[leLoA w n, leHiA w n]`, for every word `w`.
* `jonesQ_supportedIn_le`: for a knot word, `jonesQ w n` has its exponents in `[qLo w n, qHi w n]`.
* `pipeline_sound_q_le` (stage C1): `pipeline_sound_q` on the window `[qLo w n, qHi w n]` with the coefficient bound
  `jonesCoeffBound w n`: a candidate `Q` in that window that agrees with the engine, `Engine.jones g = Q(g⁻⁴)`, at
  more than `qHi w n − qLo w n` engine-generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals
  `jonesQ w n` once `2 · jonesCoeffBound w n < ∏ p`.

**The mathematics.**  `jonesPoly_supportedIn_LA` (`LeBand.lean`) bounds the exponents of `jonesPoly w n` by
`k n² + 2 LA w n − wr (n² + 2n)` above and `−k n² − 2 LB w n − wr (n² + 2n)` below, where `LA`, `LB` are the loop
totals of the all-A / all-B references of the cabled braid.  The cabling lemma `LA_eq`, `LB_eq` (`LeCable.lean`)
evaluates them: `LA w n = n (sA w − 1)`, `LB w n = n (sB w − 1)`; since `sA w, sB w ≥ 1` (`one_le_sA`,
`one_le_sB`) the natural-number subtraction is the integer one.  For a knot word, `A`-exponent `e` becomes
`q`-exponent `−e/4` (`jonesQ_coeff`), and `jonesQ_supportedIn_of` (`QVariable.lean`) turns the `A`-band into the
`q`-band `[−⌊hi/4⌋, ⌊−lo/4⌋]`, which is `[qLo w n, qHi w n]` by definition.  The soundness theorem is then
`pipeline_sound_q` with this band and the crude bound `abs_coeff_jonesQ_le` (`QSound.lean`).

**Sources.**  From this project: `jonesPoly_supportedIn_LA`, `LA`, `LB` (`LeBand.lean`), `sA`, `sB`, `one_le_sA`,
`one_le_sB` (`TL3States.lean`), `LA_eq`, `LB_eq` (`LeCable.lean`), `jonesQ`, `jonesQ_supportedIn_of`
(`QVariable.lean`), `pipeline_sound_q`, `abs_coeff_jonesQ_le` (`QSound.lean`), `jonesCoeffBound`
(`JonesBound.lean`).  Mathlib supplies `Nat.cast_sub`.

**Scope.**  The `A`-window holds for every word; the `q`-window and the soundness theorem are for knot words
(`IsKnotWord w`).  The coefficient bound here is the crude `jonesCoeffBound`; the Python engine being
`Engine.jones` is not proved here.
-/

namespace JonesRec.Recon
open LaurentPolynomial

/-- The top of Le's `A`-window: `|w| n² + 2n (sA w − 1) − wr (n² + 2n)`. -/
def leHiA (w : List ℤ) (n : ℕ) : ℤ :=
  (w.length : ℤ) * (n : ℤ) ^ 2 + 2 * (n : ℤ) * ((sA w : ℤ) - 1) - Engine.writhe w * ((n : ℤ) ^ 2 + 2 * n)

/-- The bottom of Le's `A`-window: `−|w| n² − 2n (sB w − 1) − wr (n² + 2n)`. -/
def leLoA (w : List ℤ) (n : ℕ) : ℤ :=
  -((w.length : ℤ) * (n : ℤ) ^ 2) - 2 * (n : ℤ) * ((sB w : ℤ) - 1) - Engine.writhe w * ((n : ℤ) ^ 2 + 2 * n)

/-- The bottom of Le's `q`-window: `−⌊leHiA w n / 4⌋ = ⌈−leHiA w n / 4⌉`. -/
def qLo (w : List ℤ) (n : ℕ) : ℤ := -(leHiA w n / 4)

/-- The top of Le's `q`-window: `⌊−leLoA w n / 4⌋`. -/
def qHi (w : List ℤ) (n : ℕ) : ℤ := (-leLoA w n) / 4

/-- **Le's degree bound with its centre.**  For every word `w` and colour `n`, the exponents of `jonesPoly w n`
lie in `[leLoA w n, leHiA w n]`. -/
theorem jonesPoly_supportedIn_le (w : List ℤ) (n : ℕ) : SupportedIn (jonesPoly w n) (leLoA w n) (leHiA w n) := by
  have hA : (LA w n : ℤ) = n * ((sA w : ℤ) - 1) := by
    rw [LA_eq, Nat.cast_mul, Nat.cast_sub (one_le_sA w), Nat.cast_one]
  have hB : (LB w n : ℤ) = n * ((sB w : ℤ) - 1) := by
    rw [LB_eq, Nat.cast_mul, Nat.cast_sub (one_le_sB w), Nat.cast_one]
  have h := jonesPoly_supportedIn_LA w n
  rw [hA, hB] at h
  intro e he
  have := Finset.mem_Icc.mp (h he)
  rw [Finset.mem_Icc, leLoA, leHiA]
  constructor <;> linarith [this.1, this.2]

/-- **Le's `q`-window.**  For a knot word `w`, the exponents of `jonesQ w n` lie in `[qLo w n, qHi w n]`. -/
theorem jonesQ_supportedIn_le (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) :
    SupportedIn (jonesQ w n) (qLo w n) (qHi w n) :=
  jonesQ_supportedIn_of hw (jonesPoly_supportedIn_le w n)

/-- **Pipeline soundness in `q`, Le's window (stage C1).**  With the `q`-window `[qLo w n, qHi w n]` and the bound
`jonesCoeffBound w n`: a candidate in that window that agrees with the engine, `Engine.jones g = Q(g⁻⁴)`, at more
than `qHi w n − qLo w n` generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQ w n`
once `2 · jonesCoeffBound w n < ∏ p`. -/
theorem pipeline_sound_q_le (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (qLo w n) (qHi w n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHi w n - qLo w n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBound w n < ps.prod) :
    Q = jonesQ w n :=
  pipeline_sound_q w hw n (jonesQ_supportedIn_le w hw n) (abs_coeff_jonesQ_le w hw n) hQ hps hnd s hinj hs hgood
    hval hQc hM

end JonesRec.Recon

#print axioms JonesRec.Recon.jonesPoly_supportedIn_le
#print axioms JonesRec.Recon.jonesQ_supportedIn_le
#print axioms JonesRec.Recon.pipeline_sound_q_le
