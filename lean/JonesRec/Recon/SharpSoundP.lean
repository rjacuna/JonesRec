import JonesRec.Recon.CoeffLinP
import JonesRec.Recon.Plat.QSound

/-!
# The sharp certification theorem for plats: Le's window and the linear coefficient bound

`Recon/SharpSoundM.lean` states the soundness of `skein/modjones.py --certify` for the Markov closure of a braid on
any number of strands with Le's window and the linear-exponent coefficient bound.  This file does the same for a plat
knot `P` on `2b` strands with any non-crossing cup and cap pairings (the `plat` and `plat2b` routes), run on the plat
engine `EngineP.jones`, against the Laurent polynomials `jonesPolyP P n` (in `A`) and `jonesQP P n` (in `q = A⁻⁴`),
under the plat parity `PlatParity P` (`Recon/Plat/Twist.lean`).  It is stage C2 for plats; `Recon/Plat/QSound.lean`
has stages C0 and C1, with the crude bound.

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `P` is a plat knot (`IsPlatKnot P`: `b ≥ 1`, letters in
`1, …, 2b − 1`, non-crossing pairings, one component) with `PlatParity P`, and `n` the colour.
* `pipeline_sound_sharpP` (stage C2): `pipeline_sound_qP` on Le's `q`-window `[qLoP P n, qHiP P n]`
  (`Recon/Le/WindowP.lean`) with the linear-exponent bound `jonesCoeffBoundLinP P n = (n + 1)^{b − 1} · 3^{n |w|}`
  (`Recon/CoeffLinP.lean`).  Let `Q` be a candidate integral Laurent polynomial with exponents in
  `[qLoP P n, qHiP P n]`.  Suppose that for each prime `p` of a list of distinct primes there is a set `s p` of units
  `g` of `GF(p)` with `EngineGenericP g P.b n` (`[j]_g ≠ 0` for `1 ≤ j ≤ platGenOrder P.b n`), on which
  `g ↦ g⁻⁴` is injective, with more than `qHiP P n − qLoP P n` elements, such that `EngineP.jones g P n = Q(g⁻⁴)`
  for each of them; that `|2 Q_j| < ∏ p` for every `j`; and that `2 · jonesCoeffBoundLinP P n < ∏ p`.  Then
  `Q = jonesQP P n`, so the coefficient of `q^j` in `Q` is that of `A^{-4j}` in `jonesPolyP P n`
  (`coeff_eq_of_certifiedP`, `Recon/Plat/QSound.lean`).
* `jones_integrality_sharpP`: every exponent of `jonesPolyP P n` is divisible by `4`; its exponents lie in Le's
  window `[leLoP P n, leHiP P n]`; each of its coefficients is at most `jonesCoeffBoundLinP P n` in absolute value;
  and at every nonzero point `A` of every field `K` with `EngineGenericP A P.b n` the plat engine's value
  `EngineP.jones A P n` is `jonesQP P n` evaluated at `A⁻⁴`.
* `pipeline_sound_sharpP_ofBraid`, `jones_integrality_sharpP_ofBraid` (nested plats): for a knot word `w` on
  `k + 1` strands (`Valid k w`, `IsKnotWordM k w`), the plat headlines on the nested plat `Plat.ofBraid (k + 1) w`
  yield the conclusions of `pipeline_sound_sharpM` and `jones_integrality_sharpM` (`Recon/SharpSoundM.lean`) from
  their own hypotheses: the same window `[qLoM k w n, qHiM k w n]`, the same bound `jonesCoeffBoundLinM k w n`, the
  same polynomials `jonesPolyM k w n` and `jonesQM k w n`.  So the Markov certification is the nested case of the
  plat one; `pipeline_sound_sharpM` keeps its own proof.

**The mathematics.**  Nothing new is proved here; the file assembles four results.  The band is
`jonesQP_supportedIn_le` (`Recon/Le/WindowP.lean`, from `jonesPolyP_supportedIn_le` of `Recon/Le/BandP.lean`).  The
coefficient bound is `abs_coeff_jonesQP_le_lin` (`Recon/CoeffLinP.lean`: the discrete Cauchy bound on a grid of the
unit circle, with the value bound of `Recon/CoeffP/Norm.lean`).  The divisibility by `4` is
`jonesPolyP_exponent_dvd_four` and the specialisation in `q` is `jonesP_eq_eval_q` (`Recon/Plat/QVariable.lean`).
The soundness theorem is `pipeline_sound_qP` (`Recon/Plat/QSound.lean`) with this band and bound.  The nested-plat
remarks rewrite along `qLoP_ofBraid`, `qHiP_ofBraid` (`Recon/Le/WindowP.lean`), `leLoP_ofBraid`, `leHiP_ofBraid`
(`Recon/Le/BandP.lean`), `jonesPolyP_ofBraid` (`Recon/Plat/Integrality.lean`), `jonesQP_ofBraid`
(`Recon/Plat/QVariable.lean`) and `jonesCoeffBoundLinP_ofBraid` (`Recon/CoeffLinP.lean`), with
`isPlatKnot_ofBraid` (`Engine/Plat/Data.lean`) and `platParity_ofBraid` (`Recon/Plat/Twist.lean`).

**Sources.**  From this project: `pipeline_sound_qP`, `coeff_eq_of_certifiedP` (`Recon/Plat/QSound.lean`); `qLoP`,
`qHiP`, `jonesQP_supportedIn_le` (`Recon/Le/WindowP.lean`); `leLoP`, `leHiP`, `jonesPolyP_supportedIn_le`
(`Recon/Le/BandP.lean`); `jonesCoeffBoundLinP`, `abs_coeff_jonesPolyP_le_lin`, `abs_coeff_jonesQP_le_lin`
(`Recon/CoeffLinP.lean`); `jonesQP`, `jonesPolyP_exponent_dvd_four`, `jonesP_eq_eval_q`
(`Recon/Plat/QVariable.lean`); `PlatParity` (`Recon/Plat/Twist.lean`); `EngineP.jones`, `EngineGenericP`,
`platGenOrder` (`Engine/Plat/Algorithm.lean`); `IsPlatKnot`, `Plat.ofBraid` (`Engine/Plat/Data.lean`).

**Scope.**  Plat knots only, and only under `PlatParity P`: that every plat knot satisfies it is not proved here (on
nested plats it is, `platParity_ofBraid`).  The hypotheses `hs`, `hinj`, `hgood`, `hval`, `hQc` and the plat parity
are about the plat and the points and values of a run, and are to be checked at run time; that the Python engine
computes `EngineP.jones` is tested, not proved.  The statements with the crude bound (`pipeline_sound_q_crudeP`,
`pipeline_sound_q_leP`, `jones_integrality_P`) stay; `jonesCoeffBoundLinP_le_crude` shows the new bound is never
larger.
-/

namespace JonesRec.Recon
open LaurentPolynomial JonesRec.TLC JonesRec.Engine.Plat JonesRec.Recon.Le

/-- **Pipeline soundness in `q`, plats, sharp (stage C2).**  With Le's `q`-window `[qLoP P n, qHiP P n]` and the
bound `jonesCoeffBoundLinP P n = (n + 1)^{b − 1} · 3^{n |w|}`: for a plat knot with the plat parity, a candidate in
that window that agrees with the plat engine, `EngineP.jones g P n = Q(g⁻⁴)`, at more than `qHiP P n − qLoP P n`
generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQP P n` once
`2 · jonesCoeffBoundLinP P n < ∏ p`. -/
theorem pipeline_sound_sharpP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q (qLoP P n) (qHiP P n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHiP P n - qLoP P n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) P.b n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) P n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundLinP P n < ps.prod) :
    Q = jonesQP P n :=
  pipeline_sound_qP P hP hpar n (jonesQP_supportedIn_le P hP hpar n) (abs_coeff_jonesQP_le_lin P hP hpar n) hQ
    hps hnd s hinj hs hgood hval hQc hM

/-- **Integrality, plats, sharp.**  For a plat knot `P` with the plat parity and colour `n`: every exponent of
`jonesPolyP P n` is divisible by `4`; its exponents lie in Le's window `[leLoP P n, leHiP P n]`; its coefficients are
at most `(n + 1)^{b − 1} · 3^{n |w|}` in absolute value; and at every nonzero point `A` of every field with
`EngineGenericP A P.b n` the plat engine's value `EngineP.jones A P n` is `jonesQP P n` evaluated at `A⁻⁴`. -/
theorem jones_integrality_sharpP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) :
    (∀ e, (jonesPolyP P n).coeff e ≠ 0 → 4 ∣ e) ∧
    SupportedIn (jonesPolyP P n) (leLoP P n) (leHiP P n) ∧
    (∀ e, |(jonesPolyP P n).coeff e| ≤ jonesCoeffBoundLinP P n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGenericP A P.b n →
      EngineP.jones A P n = eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQP P n) :=
  ⟨jonesPolyP_exponent_dvd_four P hP hpar n, jonesPolyP_supportedIn_le P hP.1 n,
    abs_coeff_jonesPolyP_le_lin P hP n, fun _ _ _ A hA hq => jonesP_eq_eval_q P hP hpar n A hA hq⟩

/-- **Nested plats: `pipeline_sound_sharpP` on `Plat.ofBraid (k + 1) w` gives `pipeline_sound_sharpM`.**  For a knot
word `w` on `k + 1` strands, the hypotheses of `pipeline_sound_sharpM` (`Recon/SharpSoundM.lean`: the window
`[qLoM k w n, qHiM k w n]`, the bound `jonesCoeffBoundLinM k w n`, and the plat engine on the nested plat) give its
conclusion `Q = jonesQM k w n` through the plat theorem. -/
theorem pipeline_sound_sharpP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q (qLoM k w n) (qHiM k w n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHiM k w n - qLoM k w n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) (k + 1) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) (Engine.Plat.ofBraid (k + 1) w) n =
        eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundLinM k w n < ps.prod) :
    Q = jonesQM k w n := by
  rw [← jonesQP_ofBraid k w hv hw n]
  refine pipeline_sound_sharpP (Engine.Plat.ofBraid (k + 1) w) (isPlatKnot_ofBraid k w hv hw)
    (platParity_ofBraid k w hv hw) n (by rwa [qLoP_ofBraid k w hv, qHiP_ofBraid k w hv]) hps hnd s hinj
    (fun p hp => by rw [qLoP_ofBraid k w hv, qHiP_ofBraid k w hv]; exact hs p hp) hgood hval hQc
    (by rwa [jonesCoeffBoundLinP_ofBraid])

/-- **Nested plats: `jones_integrality_sharpP` on `Plat.ofBraid (k + 1) w` gives `jones_integrality_sharpM`.**  For
a knot word `w` on `k + 1` strands, the four conclusions of `jones_integrality_sharpM` (`Recon/SharpSoundM.lean`),
stated with `jonesPolyM`, Le's window `[leLoM k w n, leHiM k w n]`, `jonesCoeffBoundLinM` and `jonesQM`, follow from
the plat statement on the nested plat. -/
theorem jones_integrality_sharpP_ofBraid (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) :
    (∀ e, (jonesPolyM k w n).coeff e ≠ 0 → 4 ∣ e) ∧
    SupportedIn (jonesPolyM k w n) (leLoM k w n) (leHiM k w n) ∧
    (∀ e, |(jonesPolyM k w n).coeff e| ≤ jonesCoeffBoundLinM k w n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGenericP A (k + 1) n →
      EngineP.jones A (Engine.Plat.ofBraid (k + 1) w) n =
        eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQM k w n) := by
  have h := jones_integrality_sharpP (Engine.Plat.ofBraid (k + 1) w) (isPlatKnot_ofBraid k w hv hw)
    (platParity_ofBraid k w hv hw) n
  rwa [jonesPolyP_ofBraid k w hv hw n, leLoP_ofBraid k w hv, leHiP_ofBraid k w hv, jonesCoeffBoundLinP_ofBraid,
    jonesQP_ofBraid k w hv hw n] at h

end JonesRec.Recon

#print axioms JonesRec.Recon.pipeline_sound_sharpP
#print axioms JonesRec.Recon.jones_integrality_sharpP
#print axioms JonesRec.Recon.pipeline_sound_sharpP_ofBraid
#print axioms JonesRec.Recon.jones_integrality_sharpP_ofBraid
