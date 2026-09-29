import JonesRec.Recon.QVariable
import JonesRec.Recon.JonesSound

/-!
# Soundness of the modular Jones pipeline in the variable `q = A⁻⁴`

`skein/modjones.py` does not interpolate the engine's values in `A`: at each prime `p` it evaluates the engine at
points `a` of `GF(p)` and interpolates in `q = a⁻⁴` on a window `[lo, hi]` of `q`-exponents, then lifts the
coefficients by CRT and the symmetric residue.  `JonesSound.lean` certifies the `A`-version of this chain; this file
certifies the `q`-version, using the Laurent polynomial `jonesQ w n` of `QVariable.lean` (`jonesPoly w n` is
`jonesQ w n` evaluated at `A⁻⁴`).

**Headlines** (namespace `JonesRec.Recon`).
* `pipeline_sound_q`: for a 3-braid knot word `w`, colour `n`, and any *proved* `q`-band `[lo, hi]` for
  `jonesQ w n` and *proved* bound `B` on its coefficients: let `Q` be a candidate integral Laurent polynomial with
  exponents in `[lo, hi]`.  Suppose that for each prime `p` of a list of distinct primes there is a set `s p` of
  engine-generic units `g` of `GF(p)` (`EngineGeneric`: `[k]_g ≠ 0` for `1 ≤ k ≤ 3n + 1`) on which `g ↦ g⁻⁴` is
  injective, with more than `hi - lo` elements, such that `Engine.jones g w n = Q(g⁻⁴)` for each of them; that
  `|2 Q_j| < ∏ p` for every `j`; and that `2B < ∏ p`.  Then `Q = jonesQ w n`.
* `pipeline_sound_q_crude`: the instance with the band and bound proved in `JonesBound.lean`: the `q`-window
  `[-⌊R/4⌋, ⌊R/4⌋]` with `R = jonesRadius w n`, and `B = jonesCoeffBound w n`.
* `coeff_eq_of_certified`: the reading of the conclusion: the coefficient of `q^j` in a certified `Q` is the
  coefficient of `A^{-4j}` in `jonesPoly w n`.

The hypothesis `Engine.jones g w n = Q(g⁻⁴)` is the "candidate agrees with the engine" form: it is checked at run
time by evaluating the per-prime interpolant at the points used, so the file needs no statement about how the
interpolant was computed (Newton or Vandermonde) or how the lift was combined.

**The mathematics.**  At one prime, the engine's value at a generic unit `g` is `jonesQ w n` evaluated at `g⁻⁴`
(`jones_eq_eval_q`).  So `Q` and `jonesQ w n` agree at every point of the image of `s p` under `g ↦ g⁻⁴`, which has
as many elements as `s p` by injectivity.  Two integral Laurent polynomials supported in `[lo, hi]` that agree at
more than `hi - lo` distinct units of `GF(p)` are coefficientwise congruent mod `p`
(`coeff_modEq_of_supportedIn_of_eval_eq`, `LaurentInterp.lean`).  Over pairwise coprime moduli, integers congruent
modulo each with `|2a|, |2b| < ∏ p` are equal (`eq_of_modEq_list_abs`, `pairwise_coprime_of_primes`,
`CRT.lean`).  For the crude instance, `jonesQ_supportedIn_of` turns the `A`-band `[-R, R]` of
`jonesPoly_supportedIn` into the `q`-band, and `jonesQ_coeff` with `abs_coeff_jonesPoly_le` bounds the
coefficients of `jonesQ w n`.

**Sources.**  Mathlib supplies `Finset.card_image_of_injOn`, `Units.ext`, `LaurentPolynomial.ext` and `abs_mul`.
From this project: `jones_eq_eval_q`, `jonesQ_coeff`, `jonesQ_supportedIn_of` (`QVariable.lean`),
`EngineGeneric` (`Pipeline.lean`), `jonesRadius`, `jonesCoeffBound`, `jonesPoly_supportedIn`,
`abs_coeff_jonesPoly_le` (`JonesBound.lean`) and the lemmas named above.

**Scope.**  Knots only (`IsKnotWord w`).  The crude window and bound are sufficient but not sharp; the soundness
theorem itself takes any proved band and bound.  The Python engine being `Engine.jones` is not proved here.
-/

namespace JonesRec.Recon
open LaurentPolynomial

/-- **One prime, in `q`.**  A candidate in a `q`-band of `jonesQ w n` that agrees with the engine, `Q(g⁻⁴)`, at
more than `hi - lo` generic units `g` of `GF(p)` with distinct `g⁻⁴` is coefficientwise congruent to `jonesQ w n`
mod `p`. -/
theorem coeff_modEq_of_engine_q (p : ℕ) [Fact p.Prime] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {lo hi : ℤ}
    (hP : SupportedIn (jonesQ w n) lo hi) {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q lo hi)
    (s : Finset (ZMod p)ˣ) (hinj : Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) s)
    (hs : hi - lo < s.card) (hgood : ∀ g ∈ s, EngineGeneric (g : ZMod p) n)
    (hval : ∀ g ∈ s, Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (j : ℤ) : Q.coeff j ≡ (jonesQ w n).coeff j [ZMOD p] := by
  refine coeff_modEq_of_supportedIn_of_eval_eq hQ hP (s.image fun g => g ^ (-4 : ℤ))
    (by rw [Finset.card_image_of_injOn hinj]; exact hs) (fun x hx => ?_) j
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
  have hmk : Units.mk0 (g : ZMod p) g.ne_zero = g := Units.ext rfl
  rw [← hval g hg, jones_eq_eval_q w hw n (g : ZMod p) g.ne_zero (hgood g hg), hmk]

/-- **Pipeline soundness in `q`, for any proved band and coefficient bound.**  A candidate `Q` in the band that
agrees with the engine, `Engine.jones g = Q(g⁻⁴)`, at more than `hi - lo` generic units per prime with distinct
`g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQ w n` once `2B < ∏ p`. -/
theorem pipeline_sound_q (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {lo hi : ℤ} {B : ℕ}
    (hP : SupportedIn (jonesQ w n) lo hi) (hB : ∀ j, |(jonesQ w n).coeff j| ≤ B)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q lo hi)
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, hi - lo < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * B < ps.prod) :
    Q = jonesQ w n := by
  refine LaurentPolynomial.ext fun j => ?_
  refine eq_of_modEq_list_abs (pairwise_coprime_of_primes hps hnd) (fun p hp => ?_) (hQc j) ?_
  · haveI : Fact p.Prime := ⟨hps p hp⟩
    exact coeff_modEq_of_engine_q p w hw n hP hQ (s p) (hinj p hp) (hs p hp) (hgood p hp) (hval p hp) j
  · rw [abs_mul, abs_two]
    have := hB j
    have hM' : 2 * (B : ℤ) < ((ps.prod : ℕ) : ℤ) := by exact_mod_cast hM
    linarith

/-- The crude `q`-band: `jonesQ w n` has exponents in `[-⌊R/4⌋, ⌊R/4⌋]`, `R = jonesRadius w n`. -/
theorem jonesQ_supportedIn_crude (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) :
    SupportedIn (jonesQ w n) (-((jonesRadius w n / 4 : ℕ) : ℤ)) ((jonesRadius w n / 4 : ℕ) : ℤ) := by
  have h := jonesQ_supportedIn_of hw (jonesPoly_supportedIn w n)
  intro j hj
  have := Finset.mem_Icc.mp (h hj)
  rw [Finset.mem_Icc]
  omega

/-- The crude coefficient bound in `q`: every coefficient of `jonesQ w n` is at most `jonesCoeffBound w n` in
absolute value. -/
theorem abs_coeff_jonesQ_le (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (j : ℤ) :
    |(jonesQ w n).coeff j| ≤ jonesCoeffBound w n := by
  rw [jonesQ_coeff w hw n j]; exact abs_coeff_jonesPoly_le w n _

/-- **Pipeline soundness in `q`, crude window (stage C0).**  With the `q`-window `[-⌊R/4⌋, ⌊R/4⌋]`,
`R = jonesRadius w n`, and the bound `jonesCoeffBound w n`: a candidate in that window that agrees with the engine,
`Engine.jones g = Q(g⁻⁴)`, at more than `2⌊R/4⌋` generic units per prime with distinct `g⁻⁴`, and has
`|2 Q_j| < ∏ p`, equals `jonesQ w n` once `2 · jonesCoeffBound w n < ∏ p`. -/
theorem pipeline_sound_q_crude (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (-((jonesRadius w n / 4 : ℕ) : ℤ)) ((jonesRadius w n / 4 : ℕ) : ℤ))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, 2 * (jonesRadius w n / 4) < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBound w n < ps.prod) :
    Q = jonesQ w n :=
  pipeline_sound_q w hw n (jonesQ_supportedIn_crude w hw n) (abs_coeff_jonesQ_le w hw n) hQ hps hnd s hinj
    (fun p hp => by have := hs p hp; omega) hgood hval hQc hM

/-- **Reading a certified candidate.**  If `Q = jonesQ w n` (the conclusion of `pipeline_sound_q` and its
instances), the coefficient of `q^j` in `Q` is the coefficient of `A^{-4j}` in `jonesPoly w n`. -/
theorem coeff_eq_of_certified (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {Q : ℤ[T;T⁻¹]} (h : Q = jonesQ w n)
    (j : ℤ) : Q.coeff j = (jonesPoly w n).coeff (-4 * j) := by
  rw [h, jonesQ_coeff w hw n j]

end JonesRec.Recon

#print axioms JonesRec.Recon.coeff_modEq_of_engine_q
#print axioms JonesRec.Recon.pipeline_sound_q
#print axioms JonesRec.Recon.jonesQ_supportedIn_crude
#print axioms JonesRec.Recon.abs_coeff_jonesQ_le
#print axioms JonesRec.Recon.pipeline_sound_q_crude
#print axioms JonesRec.Recon.coeff_eq_of_certified
