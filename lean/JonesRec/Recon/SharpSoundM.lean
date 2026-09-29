import JonesRec.Recon.CoeffLinM
import JonesRec.Recon.MStrand.QSound
import JonesRec.Recon.Le.WindowM

/-!
# The sharp certification theorem on `m` strands: Le's window and the linear coefficient bound

`Recon/SharpSound.lean` states the soundness of `skein/modjones.py --certify` for a 3-braid knot word with Le's
centred window and the linear-exponent coefficient bound, and collects what is known about `jonesPoly w n` into one
statement.  This file does the same for the Markov closure of a braid on `m = k + 1` strands, for every `k`, run on
the plat engine `EngineP.jones` with the word drawn as the nested plat `Plat.ofBraid (k + 1) w`, against the Laurent
polynomials `jonesPolyM k w n` (in `A`) and `jonesQM k w n` (in `q = A⁻⁴`).

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `w` is a knot word on `k + 1` strands (`Valid k w`: letters
`±1, …, ±k`; `IsKnotWordM k w`: its permutation is one `(k + 1)`-cycle) and `n` the colour.
* `pipeline_sound_sharpM` (stage C2): `pipeline_sound_qM` on Le's centred `q`-window `[qLoM k w n, qHiM k w n]`
  (`Recon/Le/WindowM.lean`) with the linear-exponent bound `jonesCoeffBoundLinM k w n = (n + 1)^k · 3^{n |w|}`
  (`Recon/CoeffLinM.lean`).  Let `Q` be a candidate integral Laurent polynomial with exponents in
  `[qLoM k w n, qHiM k w n]`.  Suppose that for each prime `p` of a list of distinct primes there is a set `s p` of
  units `g` of `GF(p)` with `EngineGenericP g (k + 1) n` (`[j]_g ≠ 0` for `1 ≤ j ≤ (k + 1) n + 1`), on which
  `g ↦ g⁻⁴` is injective, with more than `qHiM k w n − qLoM k w n` elements, such that
  `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)` for each of them; that `|2 Q_j| < ∏ p` for every `j`; and
  that `2 · jonesCoeffBoundLinM k w n < ∏ p`.  Then `Q = jonesQM k w n`, so the coefficient of `q^j` in `Q` is that
  of `A^{-4j}` in `jonesPolyM k w n` (`coeff_eq_of_certifiedM`, `Recon/MStrand/QSound.lean`).
* `jones_integrality_sharpM`: every exponent of `jonesPolyM k w n` is divisible by `4`; its exponents lie in Le's
  window `[leLoM k w n, leHiM k w n]`; each of its coefficients is at most `jonesCoeffBoundLinM k w n` in absolute
  value; and at every nonzero point `A` of every field `K` with `EngineGenericP A (k + 1) n` the plat engine's value
  `EngineP.jones A (Plat.ofBraid (k + 1) w) n` is `jonesQM k w n` evaluated at `A⁻⁴`.
* `pipeline_sound_sharpM_two`, `jones_integrality_sharpM_two` (three strands): for a 3-braid knot word (`Valid 2 w`,
  `IsKnotWord w`) the case `k = 2` of the two headlines yields the conclusions of `pipeline_sound_sharp` and
  `jones_integrality_sharp` (`Recon/SharpSound.lean`) from their own hypotheses plus `Valid 2 w`: the same window
  `[qLo w n, qHi w n]`, the same bound `jonesCoeffBoundLin w n`, the same genericity `EngineGeneric g n`
  (`platGenOrder 3 n = 3n + 1`) and the same engine values `Engine.jones g w n`.

**The mathematics.**  Nothing new is proved here; the file assembles four results.  The band is
`jonesQM_supportedIn_le` (`Recon/Le/WindowM.lean`: the loop-count bound with the cabling lemma `LAM_eq`, `LBM_eq`
of `Recon/Le/BandM.lean`, carried to `q` by `jonesQM_supportedIn_of`).  The coefficient bound is
`abs_coeff_jonesQM_le_lin` (`Recon/CoeffLinM.lean`: the discrete Cauchy bound on a grid of the unit circle, with the
`m`-block value bound of `Recon/CoeffM/Norm.lean`).  The divisibility by `4` is `jonesPolyM_exponent_dvd_four` and
the specialisation in `q` is `jonesM_eq_eval_q` (`Recon/MStrand/QVariable.lean`, `Recon/MStrand/QSound.lean`; the
latter rests on `jonesM_eq_eval_engine`, `Recon/Plat/Specialise.lean`).  The soundness theorem is
`pipeline_sound_qM` with this band and bound.  The three-strand remarks rewrite along `qLoM_two`, `qHiM_two`,
`leLoM_two`, `leHiM_two`, `jonesQM_two`, `jonesPolyM_two`, `jonesCoeffBoundLinM_two` and `wordPermM_two`, and
compare the engines by `jonesM_three` (`Recon/Plat/Specialise.lean`: on the nested 6-plat the plat engine is the
3-strand engine at every point generic at order `3n + 1`).

**Sources.**  From this project: `pipeline_sound_qM`, `jonesM_eq_eval_q` (`Recon/MStrand/QSound.lean`); `qLoM`,
`qHiM`, `jonesQM_supportedIn_le`, `qLoM_two`, `qHiM_two` (`Recon/Le/WindowM.lean`); `leLoM`, `leHiM`,
`jonesPolyM_supportedIn_le`, `leLoM_two`, `leHiM_two` (`Recon/Le/BandM.lean`); `jonesCoeffBoundLinM`,
`abs_coeff_jonesPolyM_le_lin`, `abs_coeff_jonesQM_le_lin`, `jonesCoeffBoundLinM_two` (`Recon/CoeffLinM.lean`);
`jonesQM`, `jonesPolyM_exponent_dvd_four`, `jonesQM_two` (`Recon/MStrand/QVariable.lean`); `jonesPolyM_two`
(`Recon/MStrand/Integrality.lean`); `wordPermM_two` (`Recon/MStrand/Merge.lean`); `jonesM_three`
(`Recon/Plat/Specialise.lean`); `EngineP.jones`, `EngineGenericP`, `platGenOrder` (`Engine/Plat/Algorithm.lean`);
`Plat.ofBraid` (`Engine/Plat/Data.lean`).

**Scope.**  Knots only (`IsKnotWordM k w`), Markov closures only: the plat theorems for other pairings are not
stated here.  The hypotheses `hs`, `hinj`, `hgood`, `hval` and `hQc` of `pipeline_sound_sharpM` are about the points
and values of a run, and are checked at run time by the Python; that the Python engine computes `EngineP.jones` is
tested, not proved.  The statements with the crude window or bound (`pipeline_sound_q_crudeM`,
`pipeline_sound_q_leM`) stay.  The 3-strand theorems of `Recon/SharpSound.lean` are not changed; the remarks show
they are the case `k = 2` of this file's, and `pipeline_sound_sharp` keeps its own proof on the 3-strand engine.
-/

namespace JonesRec.Recon
open LaurentPolynomial JonesRec.TLC JonesRec.Engine.Plat JonesRec.Recon.Le

/-- **Pipeline soundness in `q`, `k + 1` strands, sharp (stage C2).**  With Le's `q`-window
`[qLoM k w n, qHiM k w n]` and the bound `jonesCoeffBoundLinM k w n = (n + 1)^k · 3^{n |w|}`: a candidate in that
window that agrees with the plat engine on the nested plat, `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)`, at
more than `qHiM k w n − qLoM k w n` generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals
`jonesQM k w n` once `2 · jonesCoeffBoundLinM k w n < ∏ p`. -/
theorem pipeline_sound_sharpM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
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
    Q = jonesQM k w n :=
  pipeline_sound_qM k w hv hw n (jonesQM_supportedIn_le k w hv hw n) (abs_coeff_jonesQM_le_lin k w hv hw n) hQ
    hps hnd s hinj hs hgood hval hQc hM

/-- **Integrality, sharp, `k + 1` strands.**  For a knot word `w` on `k + 1` strands and colour `n`: every exponent
of `jonesPolyM k w n` is divisible by `4`; its exponents lie in Le's window `[leLoM k w n, leHiM k w n]`; its
coefficients are at most `(n + 1)^k · 3^{n |w|}` in absolute value; and at every nonzero point `A` of every field
with `EngineGenericP A (k + 1) n` the plat engine's value on the nested plat is `jonesQM k w n` evaluated at
`A⁻⁴`. -/
theorem jones_integrality_sharpM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) :
    (∀ e, (jonesPolyM k w n).coeff e ≠ 0 → 4 ∣ e) ∧
    SupportedIn (jonesPolyM k w n) (leLoM k w n) (leHiM k w n) ∧
    (∀ e, |(jonesPolyM k w n).coeff e| ≤ jonesCoeffBoundLinM k w n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGenericP A (k + 1) n →
      EngineP.jones A (Engine.Plat.ofBraid (k + 1) w) n =
        eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQM k w n) :=
  ⟨jonesPolyM_exponent_dvd_four k w hv hw n, jonesPolyM_supportedIn_le k w hv n,
    abs_coeff_jonesPolyM_le_lin k w hv hw n, fun _ _ _ A hA hq => jonesM_eq_eval_q k w hv hw n A hA hq⟩

/-- On the nested 6-plat the plat engine's genericity is the 3-strand engine's: `platGenOrder 3 n = 3n + 1`. -/
theorem engineGenericP_three_iff {K : Type*} [Field K] (A : K) (n : ℕ) :
    EngineGenericP A 3 n ↔ EngineGeneric A n := Iff.rfl

/-- **Three strands: `pipeline_sound_sharpM` at `k = 2` gives `pipeline_sound_sharp`.**  For a 3-braid knot word,
the hypotheses of `pipeline_sound_sharp` (`Recon/SharpSound.lean`: the window `[qLo w n, qHi w n]`, the bound
`jonesCoeffBoundLin w n`, `EngineGeneric` points and the values of the 3-strand engine `Engine.jones`) give its
conclusion `Q = jonesQ w n` through the `m`-strand theorem: the window, bound and polynomial are the `k = 2` ones,
and on those points the plat engine on the nested 6-plat agrees with `Engine.jones` (`jonesM_three`). -/
theorem pipeline_sound_sharpM_two (w : List ℤ) (hv : Valid 2 w) (hw : IsKnotWord w) (n : ℕ) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (qLo w n) (qHi w n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHi w n - qLo w n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundLin w n < ps.prod) :
    Q = jonesQ w n := by
  rw [← jonesQM_two w hv n]
  refine pipeline_sound_sharpM 2 w hv (wordPermM_two w hv hw) n (by rwa [qLoM_two w hv, qHiM_two w hv]) hps hnd s
    hinj (fun p hp => by rw [qLoM_two w hv, qHiM_two w hv]; exact hs p hp) hgood (fun p _ hp g hg => ?_) hQc
    (by rwa [jonesCoeffBoundLinM_two])
  rw [jonesM_three w hw hv n (g : ZMod p) g.ne_zero (hgood p hp g hg)]
  exact hval p hp g hg

/-- **Three strands: `jones_integrality_sharpM` at `k = 2` gives `jones_integrality_sharp`.**  For a 3-braid knot
word, the four conclusions of `jones_integrality_sharp` (`Recon/SharpSound.lean`), stated with `jonesPoly`, Le's
window `[leLoA w n, leHiA w n]`, `jonesCoeffBoundLin`, `EngineGeneric` and the 3-strand engine `Engine.jones`, follow
from the `m`-strand statement at `k = 2`. -/
theorem jones_integrality_sharpM_two (w : List ℤ) (hv : Valid 2 w) (hw : IsKnotWord w) (n : ℕ) :
    (∀ k, (jonesPoly w n).coeff k ≠ 0 → 4 ∣ k) ∧
    SupportedIn (jonesPoly w n) (leLoA w n) (leHiA w n) ∧
    (∀ e, |(jonesPoly w n).coeff e| ≤ jonesCoeffBoundLin w n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGeneric A n →
      Engine.jones A w n = eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQ w n) := by
  obtain ⟨h4, hb, hc, he⟩ := jones_integrality_sharpM 2 w hv (wordPermM_two w hv hw) n
  rw [jonesPolyM_two w hv n, leLoM_two w hv, leHiM_two w hv] at *
  refine ⟨h4, hb, fun e => by rw [← jonesCoeffBoundLinM_two]; exact hc e, fun K _ _ A hA hq => ?_⟩
  rw [← jonesM_three w hw hv n A hA hq, ← jonesQM_two w hv n]
  exact he K A hA hq

end JonesRec.Recon

#print axioms JonesRec.Recon.pipeline_sound_sharpM
#print axioms JonesRec.Recon.jones_integrality_sharpM
#print axioms JonesRec.Recon.engineGenericP_three_iff
#print axioms JonesRec.Recon.pipeline_sound_sharpM_two
#print axioms JonesRec.Recon.jones_integrality_sharpM_two
