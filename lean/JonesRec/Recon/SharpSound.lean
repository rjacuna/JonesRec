import JonesRec.Recon.LeWindow
import JonesRec.Recon.CoeffLin

/-!
# The sharp certification theorem: Le's window and the linear coefficient bound

`skein/modjones.py --certify` evaluates the engine at points of `GF(p)` for several primes `p`, interpolates in
`q = A⁻⁴` on a window of `q`-exponents, and lifts the coefficients by CRT and the symmetric residue.  `QSound.lean`
proves the soundness of that chain for any proved `q`-band and any proved coefficient bound (`pipeline_sound_q`);
this file states it with the sharpest band and bound proved in this project, and collects what is known about the
integral Laurent polynomial `jonesPoly w n` into one statement.

**Headlines** (namespace `JonesRec.Recon`).
* `pipeline_sound_sharp` (stage C2): `pipeline_sound_q` on Le's centred `q`-window `[qLo w n, qHi w n]`
  (`LeWindow.lean`) with the linear-exponent bound `jonesCoeffBoundLin w n = (n + 1)² · 3^{n |w|}`
  (`CoeffLin.lean`).  For a 3-braid knot word `w` and colour `n`: let `Q` be a candidate integral Laurent polynomial
  with exponents in `[qLo w n, qHi w n]`.  Suppose that for each prime `p` of a list of distinct primes there is a set
  `s p` of engine-generic units `g` of `GF(p)` (`EngineGeneric`: `[k]_g ≠ 0` for `1 ≤ k ≤ 3n + 1`) on which
  `g ↦ g⁻⁴` is injective, with more than `qHi w n − qLo w n` elements, such that `Engine.jones g w n = Q(g⁻⁴)` for
  each of them; that `|2 Q_j| < ∏ p` for every `j`; and that `2 · jonesCoeffBoundLin w n < ∏ p`.  Then
  `Q = jonesQ w n`, so the coefficient of `q^j` in `Q` is that of `A^{-4j}` in `jonesPoly w n`
  (`coeff_eq_of_certified`, `QSound.lean`).
* `jones_integrality_sharp`: for a 3-braid knot word `w` and colour `n`, every exponent of `jonesPoly w n` is
  divisible by `4`; its exponents lie in Le's window `[leLoA w n, leHiA w n]`; each of its coefficients is at most
  `jonesCoeffBoundLin w n` in absolute value; and at every nonzero engine-generic point `A` of every field `K` the
  engine's value `Engine.jones A w n` is `jonesQ w n` evaluated at `A⁻⁴`.

**The mathematics.**  Nothing new is proved here; the file assembles four results.  The band is
`jonesQ_supportedIn_le` (`LeWindow.lean`: the loop-count bound `jonesPoly_supportedIn_LA` of `LeBand.lean` with the
cabling lemma `LA_eq`, `LB_eq` of `LeCable.lean`, carried to `q` by `jonesQ_supportedIn_of`).  The coefficient bound
is `abs_coeff_jonesQ_le_lin` (`CoeffLin.lean`: the discrete Cauchy bound on a grid of the unit circle, with the
value bound of `Coeff/Norm.lean`).  The divisibility by `4` is `jonesPoly_exponent_dvd_four` and the specialisation
in `q` is `jones_eq_eval_q` (both `QVariable.lean`; the latter rests on `jones_eq_eval_engine`, `Specialise.lean`).
The soundness theorem is `pipeline_sound_q` with this band and bound.

**Sources.**  From this project: `pipeline_sound_q`, `coeff_eq_of_certified` (`QSound.lean`); `leLoA`, `leHiA`,
`qLo`, `qHi`, `jonesPoly_supportedIn_le`, `jonesQ_supportedIn_le` (`LeWindow.lean`); `jonesCoeffBoundLin`,
`abs_coeff_jonesPoly_le_lin`, `abs_coeff_jonesQ_le_lin` (`CoeffLin.lean`); `jonesQ`,
`jonesPoly_exponent_dvd_four`, `jones_eq_eval_q` (`QVariable.lean`); `EngineGeneric` (`Pipeline.lean`).

**Scope.**  Knots only (`IsKnotWord w`).  The hypotheses `hs`, `hinj`, `hgood`, `hval` and `hQc` of
`pipeline_sound_sharp` are about the points and values of a run, and are checked at run time by the Python; that the
Python engine computes `Engine.jones` is tested, not proved.  The older statements with the crude window and bound
(`pipeline_sound_q_crude`, `pipeline_sound_q_le`, `jones_integrality`) stay.
-/

namespace JonesRec.Recon
open LaurentPolynomial

/-- **Pipeline soundness in `q`, sharp (stage C2).**  With Le's `q`-window `[qLo w n, qHi w n]` and the bound
`jonesCoeffBoundLin w n = (n + 1)² · 3^{n |w|}`: a candidate in that window that agrees with the engine,
`Engine.jones g = Q(g⁻⁴)`, at more than `qHi w n − qLo w n` generic units per prime with distinct `g⁻⁴`, and has
`|2 Q_j| < ∏ p`, equals `jonesQ w n` once `2 · jonesCoeffBoundLin w n < ∏ p`. -/
theorem pipeline_sound_sharp (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (qLo w n) (qHi w n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHi w n - qLo w n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundLin w n < ps.prod) :
    Q = jonesQ w n :=
  pipeline_sound_q w hw n (jonesQ_supportedIn_le w hw n) (abs_coeff_jonesQ_le_lin w hw n) hQ hps hnd s hinj hs
    hgood hval hQc hM

/-- **Integrality, sharp.**  For a 3-braid knot word `w` and colour `n`: every exponent of `jonesPoly w n` is
divisible by `4`; its exponents lie in Le's window `[leLoA w n, leHiA w n]`; its coefficients are at most
`(n + 1)² · 3^{n |w|}` in absolute value; and at every nonzero engine-generic point `A` of every field the engine's
value is `jonesQ w n` evaluated at `A⁻⁴`. -/
theorem jones_integrality_sharp (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) :
    (∀ k, (jonesPoly w n).coeff k ≠ 0 → 4 ∣ k) ∧
    SupportedIn (jonesPoly w n) (leLoA w n) (leHiA w n) ∧
    (∀ e, |(jonesPoly w n).coeff e| ≤ jonesCoeffBoundLin w n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGeneric A n →
      Engine.jones A w n = eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQ w n) :=
  ⟨jonesPoly_exponent_dvd_four w hw n, jonesPoly_supportedIn_le w n, abs_coeff_jonesPoly_le_lin w hw n,
    fun _ _ _ A hA hq => jones_eq_eval_q w hw n A hA hq⟩

end JonesRec.Recon

#print axioms JonesRec.Recon.pipeline_sound_sharp
#print axioms JonesRec.Recon.jones_integrality_sharp
