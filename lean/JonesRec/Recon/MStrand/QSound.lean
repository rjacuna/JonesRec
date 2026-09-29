import JonesRec.Recon.MStrand.QVariable
import JonesRec.Recon.MStrand.Bound
import JonesRec.Recon.Plat.Specialise
import JonesRec.Recon.QSound

/-!
# Soundness of the modular Jones pipeline in `q = A⁻⁴`, `m` strands

`Recon/QSound.lean` certifies `skein/modjones.py`'s `q`-interpolation for a 3-braid knot word run on the 3-strand
engine `Engine.jones`.  This file does the same for the Markov closure of a braid on `m = k + 1` strands, for every
`k`, run on the plat engine `EngineP.jones` with the word drawn as the nested plat `Plat.ofBraid (k + 1) w`, against
the Laurent polynomial `jonesQM k w n` of `Recon/MStrand/QVariable.lean`.

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `w` is a knot word on `k + 1` strands (`Valid k w`: letters
`±1, …, ±k`; `IsKnotWordM k w`: its permutation is one `(k + 1)`-cycle) and `n` the colour.
* `jonesM_eq_eval_q`: at every `A ≠ 0` of every field with `EngineGenericP A (k + 1) n` (`[j]_A ≠ 0` for
  `1 ≤ j ≤ (k + 1) n + 1`, the plat engine's own denominators),
  `EngineP.jones A (Plat.ofBraid (k + 1) w) n = eval₂ (Int.castRingHom K) (A⁻⁴) (jonesQM k w n)`.
* `pipeline_sound_qM`: for any *proved* `q`-band `[lo, hi]` for `jonesQM k w n` and *proved* bound `B` on its
  coefficients: let `Q` be a candidate integral Laurent polynomial with exponents in `[lo, hi]`.  Suppose that for
  each prime `p` of a list of distinct primes there is a set `s p` of units `g` of `GF(p)` with
  `EngineGenericP g (k + 1) n`, on which `g ↦ g⁻⁴` is injective, with more than `hi - lo` elements, such that
  `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)` for each of them; that `|2 Q_j| < ∏ p` for every `j`; and
  that `2B < ∏ p`.  Then `Q = jonesQM k w n`.
* `pipeline_sound_q_crudeM` (stage C0): the instance with the band and bound of `Recon/MStrand/Bound.lean`: the
  `q`-window `[-⌊R/4⌋, ⌊R/4⌋]` with `R = jonesRadiusM k w n`, and `B = jonesCoeffBoundCrudeM k w n`.
* `coeff_eq_of_certifiedM`: the coefficient of `q^j` in a certified `Q` is the coefficient of `A^{-4j}` in
  `jonesPolyM k w n`.

**The mathematics.**  The plat engine on the nested plat is the evaluation of `jonesPolyM k w n` at every
`EngineGenericP` point (`jonesM_eq_eval_engine`, `Recon/Plat/Specialise.lean`), and `jonesPolyM` evaluated at a unit
`x` is `jonesQM` evaluated at `x⁻⁴` (`eval₂_jonesPolyM_eq_jonesQM`); together they give `jonesM_eq_eval_q`.  The rest
is `Recon/QSound.lean`'s argument word for word: at one prime, `Q` and `jonesQM k w n` agree at the `g⁻⁴`, `g ∈ s p`,
which are more than `hi - lo` distinct units, so they are coefficientwise congruent mod `p`
(`coeff_modEq_of_supportedIn_of_eval_eq`); over the distinct primes, the symmetric lift with `|2a|, |2b| < ∏ p` is
unique (`eq_of_modEq_list_abs`, `pairwise_coprime_of_primes`).  For the crude instance, `jonesQM_supportedIn_of`
turns the `A`-band `[-R, R]` of `jonesPolyM_supportedIn` into the `q`-band, and `jonesQM_coeff` with
`abs_coeff_jonesPolyM_le` bounds the coefficients of `jonesQM k w n`.

**Sources.**  Mathlib supplies `Finset.card_image_of_injOn`, `Units.ext`, `LaurentPolynomial.ext` and `abs_mul`.
From this project: `jonesM_eq_eval_engine` (`Recon/Plat/Specialise.lean`), `EngineP.jones`, `EngineGenericP`
(`Engine/Plat/Algorithm.lean`), `Plat.ofBraid` (`Engine/Plat/Data.lean`), `jonesQM`, `eval₂_jonesPolyM_eq_jonesQM`,
`jonesQM_coeff`, `jonesQM_supportedIn_of` (`Recon/MStrand/QVariable.lean`), `jonesRadiusM`,
`jonesCoeffBoundCrudeM`, `jonesPolyM_supportedIn`, `abs_coeff_jonesPolyM_le` (`Recon/MStrand/Bound.lean`),
`coeff_modEq_of_supportedIn_of_eval_eq` (`LaurentInterp.lean`), `eq_of_modEq_list_abs`,
`pairwise_coprime_of_primes` (`CRT.lean`).

**Scope.**  Knots only (`IsKnotWordM k w`), Markov closures only (the plat theorems for other pairings are not
stated here).  The crude window and bound are sufficient but not sharp; `pipeline_sound_qM` takes any proved band
and bound.  The Python engine being `EngineP.jones` is not proved here.
-/

namespace JonesRec.Recon
open LaurentPolynomial JonesRec.TLC JonesRec.Engine.Plat

/-- **The plat engine in the variable `q = A⁻⁴`, `m` strands.**  For a knot word on `k + 1` strands, at every
`A ≠ 0` with `EngineGenericP A (k + 1) n` (`[j]_A ≠ 0` for `j ≤ (k + 1) n + 1`), the plat engine on the nested plat
is `jonesQM k w n` evaluated at `A⁻⁴`. -/
theorem jonesM_eq_eval_q {K : Type*} [Field K] (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w)
    (n : ℕ) (A : K) (hA : A ≠ 0) (hq : EngineGenericP A (k + 1) n) :
    EngineP.jones A (Engine.Plat.ofBraid (k + 1) w) n =
      eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQM k w n) := by
  rw [jonesM_eq_eval_engine k w hv hw n A hA hq, eval₂_jonesPolyM_eq_jonesQM k w hv hw n]

/-- **One prime, in `q`, `m` strands.**  A candidate in a `q`-band of `jonesQM k w n` that agrees with the plat
engine, `Q(g⁻⁴)`, at more than `hi - lo` generic units `g` of `GF(p)` with distinct `g⁻⁴` is coefficientwise
congruent to `jonesQM k w n` mod `p`. -/
theorem coeff_modEq_of_engine_qM (p : ℕ) [Fact p.Prime] (k : ℕ) (w : List ℤ) (hv : Valid k w)
    (hw : IsKnotWordM k w) (n : ℕ) {lo hi : ℤ} (hP : SupportedIn (jonesQM k w n) lo hi) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q lo hi) (s : Finset (ZMod p)ˣ) (hinj : Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) s)
    (hs : hi - lo < s.card) (hgood : ∀ g ∈ s, EngineGenericP (g : ZMod p) (k + 1) n)
    (hval : ∀ g ∈ s, EngineP.jones (g : ZMod p) (Engine.Plat.ofBraid (k + 1) w) n =
      eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (j : ℤ) : Q.coeff j ≡ (jonesQM k w n).coeff j [ZMOD p] := by
  refine coeff_modEq_of_supportedIn_of_eval_eq hQ hP (s.image fun g => g ^ (-4 : ℤ))
    (by rw [Finset.card_image_of_injOn hinj]; exact hs) (fun x hx => ?_) j
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
  have hmk : Units.mk0 (g : ZMod p) g.ne_zero = g := Units.ext rfl
  rw [← hval g hg, jonesM_eq_eval_q k w hv hw n (g : ZMod p) g.ne_zero (hgood g hg), hmk]

/-- **Pipeline soundness in `q`, `m` strands, for any proved band and coefficient bound.**  A candidate `Q` in the
band that agrees with the plat engine on the nested plat, `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)`, at
more than `hi - lo` generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQM k w n`
once `2B < ∏ p`. -/
theorem pipeline_sound_qM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) {lo hi : ℤ}
    {B : ℕ} (hP : SupportedIn (jonesQM k w n) lo hi) (hB : ∀ j, |(jonesQM k w n).coeff j| ≤ B)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q lo hi)
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, hi - lo < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) (k + 1) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) (Engine.Plat.ofBraid (k + 1) w) n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * B < ps.prod) :
    Q = jonesQM k w n := by
  refine LaurentPolynomial.ext fun j => ?_
  refine eq_of_modEq_list_abs (pairwise_coprime_of_primes hps hnd) (fun p hp => ?_) (hQc j) ?_
  · haveI : Fact p.Prime := ⟨hps p hp⟩
    exact coeff_modEq_of_engine_qM p k w hv hw n hP hQ (s p) (hinj p hp) (hs p hp) (hgood p hp) (hval p hp) j
  · rw [abs_mul, abs_two]
    have := hB j
    have hM' : 2 * (B : ℤ) < ((ps.prod : ℕ) : ℤ) := by exact_mod_cast hM
    linarith

/-- The crude `q`-band, `m` strands: `jonesQM k w n` has exponents in `[-⌊R/4⌋, ⌊R/4⌋]`,
`R = jonesRadiusM k w n`. -/
theorem jonesQM_supportedIn_crude (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) :
    SupportedIn (jonesQM k w n) (-((jonesRadiusM k w n / 4 : ℕ) : ℤ)) ((jonesRadiusM k w n / 4 : ℕ) : ℤ) := by
  have h := jonesQM_supportedIn_of hv hw (jonesPolyM_supportedIn k w n)
  intro j hj
  have := Finset.mem_Icc.mp (h hj)
  rw [Finset.mem_Icc]
  omega

/-- The crude coefficient bound in `q`, `m` strands: every coefficient of `jonesQM k w n` is at most
`jonesCoeffBoundCrudeM k w n` in absolute value. -/
theorem abs_coeff_jonesQM_le (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (j : ℤ) :
    |(jonesQM k w n).coeff j| ≤ jonesCoeffBoundCrudeM k w n := by
  rw [jonesQM_coeff k w hv hw n j]; exact abs_coeff_jonesPolyM_le k w n _

/-- **Pipeline soundness in `q`, `m` strands, crude window (stage C0).**  With the `q`-window `[-⌊R/4⌋, ⌊R/4⌋]`,
`R = jonesRadiusM k w n`, and the bound `jonesCoeffBoundCrudeM k w n`: a candidate in that window that agrees with
the plat engine on the nested plat, `EngineP.jones g (Plat.ofBraid (k + 1) w) n = Q(g⁻⁴)`, at more than `2⌊R/4⌋`
generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQM k w n` once
`2 · jonesCoeffBoundCrudeM k w n < ∏ p`. -/
theorem pipeline_sound_q_crudeM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (-((jonesRadiusM k w n / 4 : ℕ) : ℤ)) ((jonesRadiusM k w n / 4 : ℕ) : ℤ))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, 2 * (jonesRadiusM k w n / 4) < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) (k + 1) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) (Engine.Plat.ofBraid (k + 1) w) n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundCrudeM k w n < ps.prod) :
    Q = jonesQM k w n :=
  pipeline_sound_qM k w hv hw n (jonesQM_supportedIn_crude k w hv hw n) (abs_coeff_jonesQM_le k w hv hw n) hQ
    hps hnd s hinj (fun p hp => by have := hs p hp; omega) hgood hval hQc hM

/-- **Reading a certified candidate, `m` strands.**  If `Q = jonesQM k w n` (the conclusion of `pipeline_sound_qM`
and its instances), the coefficient of `q^j` in `Q` is the coefficient of `A^{-4j}` in `jonesPolyM k w n`. -/
theorem coeff_eq_of_certifiedM (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    {Q : ℤ[T;T⁻¹]} (h : Q = jonesQM k w n) (j : ℤ) : Q.coeff j = (jonesPolyM k w n).coeff (-4 * j) := by
  rw [h, jonesQM_coeff k w hv hw n j]

end JonesRec.Recon

#print axioms JonesRec.Recon.jonesM_eq_eval_q
#print axioms JonesRec.Recon.coeff_modEq_of_engine_qM
#print axioms JonesRec.Recon.pipeline_sound_qM
#print axioms JonesRec.Recon.jonesQM_supportedIn_crude
#print axioms JonesRec.Recon.abs_coeff_jonesQM_le
#print axioms JonesRec.Recon.pipeline_sound_q_crudeM
#print axioms JonesRec.Recon.coeff_eq_of_certifiedM
