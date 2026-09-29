import JonesRec.Recon.Le.BandM
import JonesRec.Recon.MStrand.QSound

/-!
# Le's centred window on `m` strands, and the pipeline certified on it

`Recon/LeWindow.lean` defines Le's `q`-window for a 3-braid knot word, proves that `jonesQ w n` lies in it, and
states the pipeline soundness theorem on it (stage C1).  This file does the same for the Markov closure of a braid
on `m = k + 1` strands, for every `k`: the window is computed from `leHiM`, `leLoM` (`Recon/Le/BandM.lean`) as `qLo`,
`qHi` are from `leHiA`, `leLoA`, the polynomial is `jonesQM k w n` (`Recon/MStrand/QVariable.lean`) and the engine is
the plat engine on the nested plat (`Recon/MStrand/QSound.lean`).

**Definitions** (namespace `JonesRec.Recon.Le`; `|w|` the length, `wr = Engine.writhe w`, `sAM k w`, `sBM k w` the
circles of the all-A / all-B state of the closed braid, `Recon/Le/StatesM.lean`, all computable).
* `leHiM k w n = |w| n² + 2n (sAM k w − 1) − wr (n² + 2n)`, `leLoM k w n = −|w| n² − 2n (sBM k w − 1) − wr (n² + 2n)`:
  the `A`-window (`Recon/Le/BandM.lean`).
* `qLoM k w n = −⌊leHiM k w n / 4⌋`, `qHiM k w n = ⌊−leLoM k w n / 4⌋`: the `q`-window, i.e. `[⌈−hi/4⌉, ⌊−lo/4⌋]`
  (Int `/` by `4` is floor division, as Python's `//`).

**Headlines.**
* `jonesQM_supportedIn_le`: for a knot word on `k + 1` strands (`Valid k w`, `IsKnotWordM k w`), `jonesQM k w n` has
  its exponents in `[qLoM k w n, qHiM k w n]`.
* `qLoM_two`, `qHiM_two`: on three strands (`Valid 2 w`) the window is the 3-strand one, `qLo w n`, `qHi w n`.
* `pipeline_sound_q_leM` (stage C1): `pipeline_sound_qM` on the window `[qLoM k w n, qHiM k w n]` with the crude
  coefficient bound `jonesCoeffBoundCrudeM k w n`: a candidate `Q` in that window that agrees with the plat engine on
  the nested plat, `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)`, at more than `qHiM k w n − qLoM k w n`
  units `g` per prime with `EngineGenericP g (k + 1) n` and distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals
  `jonesQM k w n` once `2 · jonesCoeffBoundCrudeM k w n < ∏ p`.

**The mathematics.**  `jonesPolyM_supportedIn_le` (`Recon/Le/BandM.lean`) puts the exponents of `jonesPolyM k w n`
in `[leLoM k w n, leHiM k w n]`, for every word with letters `±1, …, ±k`.  For a knot word, `A`-exponent `e` becomes
`q`-exponent `−e/4`, and `jonesQM_supportedIn_of` (`Recon/MStrand/QVariable.lean`) turns the `A`-band into the
`q`-band `[−⌊hi/4⌋, ⌊−lo/4⌋]`, which is `[qLoM k w n, qHiM k w n]` by definition.  The three-strand comparison is
`leHiM_two`, `leLoM_two` (`Recon/Le/BandM.lean`).  The soundness theorem is `pipeline_sound_qM` with this band and
the crude bound `abs_coeff_jonesQM_le` (`Recon/MStrand/QSound.lean`).

**Sources.**  From this project: `leHiM`, `leLoM`, `jonesPolyM_supportedIn_le`, `leHiM_two`, `leLoM_two`
(`Recon/Le/BandM.lean`), `jonesQM`, `jonesQM_supportedIn_of` (`Recon/MStrand/QVariable.lean`), `pipeline_sound_qM`,
`abs_coeff_jonesQM_le` (`Recon/MStrand/QSound.lean`), `jonesCoeffBoundCrudeM` (`Recon/MStrand/Bound.lean`), `qLo`,
`qHi` (`Recon/LeWindow.lean`).

**Scope.**  The `q`-window and the soundness theorem are for knot words on `k + 1` strands, Markov closures only.
The coefficient bound here is the crude `jonesCoeffBoundCrudeM`; the Python engine being `EngineP.jones` is not
proved here.
-/

namespace JonesRec.Recon.Le
open JonesRec.TLC JonesRec.Recon LaurentPolynomial

/-- The bottom of Le's `q`-window on `k + 1` strands: `−⌊leHiM k w n / 4⌋ = ⌈−leHiM k w n / 4⌉`. -/
def qLoM (k : ℕ) (w : List ℤ) (n : ℕ) : ℤ := -(leHiM k w n / 4)

/-- The top of Le's `q`-window on `k + 1` strands: `⌊−leLoM k w n / 4⌋`. -/
def qHiM (k : ℕ) (w : List ℤ) (n : ℕ) : ℤ := (-leLoM k w n) / 4

/-- **Le's `q`-window, `k + 1` strands.**  For a knot word on `k + 1` strands, the exponents of `jonesQM k w n` lie
in `[qLoM k w n, qHiM k w n]`. -/
theorem jonesQM_supportedIn_le (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) :
    SupportedIn (jonesQM k w n) (qLoM k w n) (qHiM k w n) :=
  jonesQM_supportedIn_of hv hw (jonesPolyM_supportedIn_le k w hv n)

/-- On three strands the bottom of the `q`-window is the 3-strand one. -/
theorem qLoM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : qLoM 2 w n = qLo w n := by
  rw [qLoM, qLo, leHiM_two w hv]

/-- On three strands the top of the `q`-window is the 3-strand one. -/
theorem qHiM_two (w : List ℤ) (hv : Valid 2 w) (n : ℕ) : qHiM 2 w n = qHi w n := by
  rw [qHiM, qHi, leLoM_two w hv]

/-- **Pipeline soundness in `q`, `k + 1` strands, Le's window (stage C1).**  With the `q`-window
`[qLoM k w n, qHiM k w n]` and the bound `jonesCoeffBoundCrudeM k w n`: a candidate in that window that agrees with
the plat engine on the nested plat, `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)`, at more than
`qHiM k w n − qLoM k w n` generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals
`jonesQM k w n` once `2 · jonesCoeffBoundCrudeM k w n < ∏ p`. -/
theorem pipeline_sound_q_leM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q (qLoM k w n) (qHiM k w n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHiM k w n - qLoM k w n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, Engine.Plat.EngineGenericP (g : ZMod p) (k + 1) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.Plat.EngineP.jones (g : ZMod p) (Engine.Plat.ofBraid (k + 1) w) n =
        eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundCrudeM k w n < ps.prod) :
    Q = jonesQM k w n :=
  pipeline_sound_qM k w hv hw n (jonesQM_supportedIn_le k w hv hw n) (abs_coeff_jonesQM_le k w hv hw n) hQ hps hnd
    s hinj hs hgood hval hQc hM

/-- The figure-eight word `σ₁σ₂⁻¹σ₁σ₂⁻¹`, stabilised to four strands by `σ₃`: at `n = 1` its `q`-window is
`[-2, 3]` (the unstabilised 3-strand window is `[-2, 2]`). -/
example : qLoM 3 [1, -2, 1, -2, 3] 1 = -2 ∧ qHiM 3 [1, -2, 1, -2, 3] 1 = 3 := by decide

end JonesRec.Recon.Le

#print axioms JonesRec.Recon.Le.jonesQM_supportedIn_le
#print axioms JonesRec.Recon.Le.qLoM_two
#print axioms JonesRec.Recon.Le.qHiM_two
#print axioms JonesRec.Recon.Le.pipeline_sound_q_leM
