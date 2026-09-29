import JonesRec.Recon.Le.WindowP
import JonesRec.Recon.Plat.Bound
import JonesRec.Recon.QSound

/-!
# Soundness of the modular Jones pipeline in `q = A⁻⁴`, plats

`Recon/MStrand/QSound.lean` certifies `skein/modjones.py`'s `q`-interpolation for the Markov closure of a braid, run
on the plat engine `EngineP.jones` with the word drawn as a nested plat.  This file does the same for a plat knot
`P` on `2b` strands with any non-crossing cup and cap pairings (the `plat` and `plat2b` routes), against the Laurent
polynomial `jonesQP P n` of `Recon/Plat/QVariable.lean`, **under the plat parity** `PlatParity P`
(`Recon/Plat/Twist.lean`), a decidable hypothesis to be checked per run.  The coefficient bound is the crude one,
`jonesCoeffBoundCrudeP` (`Recon/Plat/Bound.lean`): the stages certified here are C0 and C1.

**Headlines** (namespace `JonesRec.Recon`).  Throughout, `P` is a plat knot (`IsPlatKnot P`: `b ≥ 1`, letters in
`1, …, 2b − 1`, non-crossing pairings, one component) with `PlatParity P`, and `n` the colour.
* `pipeline_sound_qP`: for any *proved* `q`-band `[lo, hi]` for `jonesQP P n` and *proved* bound `B` on its
  coefficients: let `Q` be a candidate integral Laurent polynomial with exponents in `[lo, hi]`.  Suppose that for
  each prime `p` of a list of distinct primes there is a set `s p` of units `g` of `GF(p)` with
  `EngineGenericP g P.b n` (`[j]_g ≠ 0` for `1 ≤ j ≤ platGenOrder P.b n`, the plat engine's own denominators), on
  which `g ↦ g⁻⁴` is injective, with more than `hi - lo` elements, such that `EngineP.jones g P n = Q(g⁻⁴)` for each
  of them; that `|2 Q_j| < ∏ p` for every `j`; and that `2B < ∏ p`.  Then `Q = jonesQP P n`.
* `pipeline_sound_q_crudeP` (stage C0): the instance with the `q`-window `[-⌊R/4⌋, ⌊R/4⌋]`, `R = jonesRadiusP P n`,
  and `B = jonesCoeffBoundCrudeP P n`.
* `pipeline_sound_q_leP` (stage C1): the instance with Le's `q`-window `[qLoP P n, qHiP P n]`
  (`Recon/Le/WindowP.lean`) and `B = jonesCoeffBoundCrudeP P n`.
* `coeff_eq_of_certifiedP`: the coefficient of `q^j` in a certified `Q` is the coefficient of `A^{-4j}` in
  `jonesPolyP P n`.
* `jones_integrality_P`: every exponent of `jonesPolyP P n` is divisible by `4`; its exponents lie in Le's window
  `[leLoP P n, leHiP P n]`; each of its coefficients is at most `jonesCoeffBoundCrudeP P n` in absolute value; and
  at every nonzero point `A` of every field with `EngineGenericP A P.b n` the plat engine's value `EngineP.jones A P n`
  is `jonesQP P n` evaluated at `A⁻⁴`.

**The mathematics.**  Nothing new is proved here; the argument is `Recon/MStrand/QSound.lean`'s.  The plat engine
is `jonesQP P n` at `A⁻⁴` at every `EngineGenericP` point (`jonesP_eq_eval_q`, `Recon/Plat/QVariable.lean`, resting
on `jonesP_eq_eval_engine`, `Recon/Plat/EvalEngine.lean`, and the plat parity).  At one prime, `Q` and
`jonesQP P n` agree at the `g⁻⁴`, `g ∈ s p`, which are more than `hi - lo` distinct units, so they are
coefficientwise congruent mod `p` (`coeff_modEq_of_supportedIn_of_eval_eq`); over the distinct primes, the symmetric
lift with `|2a|, |2b| < ∏ p` is unique (`eq_of_modEq_list_abs`, `pairwise_coprime_of_primes`).  For the crude
window, `jonesQP_supportedIn_of` turns the `A`-band `[-R, R]` of `jonesPolyP_supportedIn` into the `q`-band; Le's
window is `jonesQP_supportedIn_le`; `jonesQP_coeff` with `abs_coeff_jonesPolyP_le` bounds the coefficients.

**Sources.**  Mathlib supplies `Finset.card_image_of_injOn`, `Units.ext`, `LaurentPolynomial.ext` and `abs_mul`.
From this project: `jonesQP`, `jonesQP_coeff`, `jonesQP_supportedIn_of`, `jonesPolyP_exponent_dvd_four`,
`jonesP_eq_eval_q` (`Recon/Plat/QVariable.lean`); `PlatParity` (`Recon/Plat/Twist.lean`); `jonesRadiusP`,
`jonesCoeffBoundCrudeP`, `jonesPolyP_supportedIn`, `abs_coeff_jonesPolyP_le` (`Recon/Plat/Bound.lean`); `qLoP`,
`qHiP`, `jonesQP_supportedIn_le` (`Recon/Le/WindowP.lean`); `leLoP`, `leHiP`, `jonesPolyP_supportedIn_le`
(`Recon/Le/BandP.lean`); `EngineP.jones`, `EngineGenericP` (`Engine/Plat/Algorithm.lean`); `IsPlatKnot`
(`Engine/Plat/Data.lean`); `coeff_modEq_of_supportedIn_of_eval_eq` (`LaurentInterp.lean`), `eq_of_modEq_list_abs`,
`pairwise_coprime_of_primes` (`CRT.lean`).

**Scope.**  Plat knots only, and only under `PlatParity P`: that every plat knot satisfies it is not proved here (on
nested plats it is, `platParity_ofBraid`).  The coefficient bound is the crude `jonesCoeffBoundCrudeP`, which
carries the cup–cap cost `2^{n |Eword P|}`; a sharp plat bound is not stated here.  The hypotheses `hs`, `hinj`,
`hgood`, `hval`, `hQc` and the plat parity are about the plat and the points and values of a run, and are to be
checked at run time; that the Python engine computes `EngineP.jones` is tested, not proved.
-/

namespace JonesRec.Recon
open LaurentPolynomial JonesRec.TLC JonesRec.Engine.Plat JonesRec.Recon.Le

/-- **One prime, in `q`, plats.**  A candidate in a `q`-band of `jonesQP P n` that agrees with the plat engine,
`Q(g⁻⁴)`, at more than `hi - lo` generic units `g` of `GF(p)` with distinct `g⁻⁴` is coefficientwise congruent to
`jonesQP P n` mod `p`. -/
theorem coeff_modEq_of_engine_qP (p : ℕ) [Fact p.Prime] (P : Engine.Plat) (hP : IsPlatKnot P)
    (hpar : PlatParity P) (n : ℕ) {lo hi : ℤ} (hPb : SupportedIn (jonesQP P n) lo hi) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q lo hi) (s : Finset (ZMod p)ˣ) (hinj : Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) s)
    (hs : hi - lo < s.card) (hgood : ∀ g ∈ s, EngineGenericP (g : ZMod p) P.b n)
    (hval : ∀ g ∈ s, EngineP.jones (g : ZMod p) P n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (j : ℤ) : Q.coeff j ≡ (jonesQP P n).coeff j [ZMOD p] := by
  refine coeff_modEq_of_supportedIn_of_eval_eq hQ hPb (s.image fun g => g ^ (-4 : ℤ))
    (by rw [Finset.card_image_of_injOn hinj]; exact hs) (fun x hx => ?_) j
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
  have hmk : Units.mk0 (g : ZMod p) g.ne_zero = g := Units.ext rfl
  rw [← hval g hg, jonesP_eq_eval_q P hP hpar n (g : ZMod p) g.ne_zero (hgood g hg), hmk]

/-- **Pipeline soundness in `q`, plats, for any proved band and coefficient bound.**  For a plat knot with the plat
parity: a candidate `Q` in the band that agrees with the plat engine, `EngineP.jones g P n = Q(g⁻⁴)`, at more than
`hi - lo` generic units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQP P n` once
`2B < ∏ p`. -/
theorem pipeline_sound_qP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) {lo hi : ℤ}
    {B : ℕ} (hPb : SupportedIn (jonesQP P n) lo hi) (hB : ∀ j, |(jonesQP P n).coeff j| ≤ B)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q lo hi)
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, hi - lo < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) P.b n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) P n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * B < ps.prod) :
    Q = jonesQP P n := by
  refine LaurentPolynomial.ext fun j => ?_
  refine eq_of_modEq_list_abs (pairwise_coprime_of_primes hps hnd) (fun p hp => ?_) (hQc j) ?_
  · haveI : Fact p.Prime := ⟨hps p hp⟩
    exact coeff_modEq_of_engine_qP p P hP hpar n hPb hQ (s p) (hinj p hp) (hs p hp) (hgood p hp) (hval p hp) j
  · rw [abs_mul, abs_two]
    have := hB j
    have hM' : 2 * (B : ℤ) < ((ps.prod : ℕ) : ℤ) := by exact_mod_cast hM
    linarith

/-- The crude `q`-band, plats: for a plat knot with the plat parity, `jonesQP P n` has exponents in
`[-⌊R/4⌋, ⌊R/4⌋]`, `R = jonesRadiusP P n`. -/
theorem jonesQP_supportedIn_crude (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) :
    SupportedIn (jonesQP P n) (-((jonesRadiusP P n / 4 : ℕ) : ℤ)) ((jonesRadiusP P n / 4 : ℕ) : ℤ) := by
  have h := jonesQP_supportedIn_of hP hpar (jonesPolyP_supportedIn P n)
  intro j hj
  have := Finset.mem_Icc.mp (h hj)
  rw [Finset.mem_Icc]
  omega

/-- The crude coefficient bound in `q`, plats: for a plat knot with the plat parity, every coefficient of
`jonesQP P n` is at most `jonesCoeffBoundCrudeP P n` in absolute value. -/
theorem abs_coeff_jonesQP_le (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) (j : ℤ) :
    |(jonesQP P n).coeff j| ≤ jonesCoeffBoundCrudeP P n := by
  rw [jonesQP_coeff P hP hpar n j]; exact abs_coeff_jonesPolyP_le P n _

/-- **Pipeline soundness in `q`, plats, crude window (stage C0).**  With the `q`-window `[-⌊R/4⌋, ⌊R/4⌋]`,
`R = jonesRadiusP P n`, and the bound `jonesCoeffBoundCrudeP P n`: for a plat knot with the plat parity, a candidate
in that window that agrees with the plat engine, `EngineP.jones g P n = Q(g⁻⁴)`, at more than `2⌊R/4⌋` generic
units per prime with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQP P n` once
`2 · jonesCoeffBoundCrudeP P n < ∏ p`. -/
theorem pipeline_sound_q_crudeP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ)
    {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (-((jonesRadiusP P n / 4 : ℕ) : ℤ)) ((jonesRadiusP P n / 4 : ℕ) : ℤ))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, 2 * (jonesRadiusP P n / 4) < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) P.b n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) P n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundCrudeP P n < ps.prod) :
    Q = jonesQP P n :=
  pipeline_sound_qP P hP hpar n (jonesQP_supportedIn_crude P hP hpar n) (abs_coeff_jonesQP_le P hP hpar n) hQ
    hps hnd s hinj (fun p hp => by have := hs p hp; omega) hgood hval hQc hM

/-- **Pipeline soundness in `q`, plats, Le's window (stage C1).**  With the `q`-window `[qLoP P n, qHiP P n]` and
the bound `jonesCoeffBoundCrudeP P n`: for a plat knot with the plat parity, a candidate in that window that agrees
with the plat engine, `EngineP.jones g P n = Q(g⁻⁴)`, at more than `qHiP P n − qLoP P n` generic units per prime
with distinct `g⁻⁴`, and has `|2 Q_j| < ∏ p`, equals `jonesQP P n` once `2 · jonesCoeffBoundCrudeP P n < ∏ p`. -/
theorem pipeline_sound_q_leP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ)
    {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q (qLoP P n) (qHiP P n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ)
    (hinj : ∀ p ∈ ps, Set.InjOn (fun g : (ZMod p)ˣ => g ^ (-4 : ℤ)) (s p))
    (hs : ∀ p ∈ ps, qHiP P n - qLoP P n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGenericP (g : ZMod p) P.b n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      EngineP.jones (g : ZMod p) P n = eval₂ (Int.castRingHom (ZMod p)) (g ^ (-4 : ℤ)) Q)
    (hQc : ∀ j, |2 * Q.coeff j| < ps.prod) (hM : 2 * jonesCoeffBoundCrudeP P n < ps.prod) :
    Q = jonesQP P n :=
  pipeline_sound_qP P hP hpar n (jonesQP_supportedIn_le P hP hpar n) (abs_coeff_jonesQP_le P hP hpar n) hQ
    hps hnd s hinj hs hgood hval hQc hM

/-- **Reading a certified candidate, plats.**  If `Q = jonesQP P n` (the conclusion of `pipeline_sound_qP` and its
instances), the coefficient of `q^j` in `Q` is the coefficient of `A^{-4j}` in `jonesPolyP P n`. -/
theorem coeff_eq_of_certifiedP (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ)
    {Q : ℤ[T;T⁻¹]} (h : Q = jonesQP P n) (j : ℤ) : Q.coeff j = (jonesPolyP P n).coeff (-4 * j) := by
  rw [h, jonesQP_coeff P hP hpar n j]

/-- **Integrality, plats, stage C1.**  For a plat knot `P` with the plat parity and colour `n`: every exponent of
`jonesPolyP P n` is divisible by `4`; its exponents lie in Le's window `[leLoP P n, leHiP P n]`; its coefficients
are at most `jonesCoeffBoundCrudeP P n` in absolute value; and at every nonzero point `A` of every field with
`EngineGenericP A P.b n` the plat engine's value is `jonesQP P n` evaluated at `A⁻⁴`. -/
theorem jones_integrality_P (P : Engine.Plat) (hP : IsPlatKnot P) (hpar : PlatParity P) (n : ℕ) :
    (∀ e, (jonesPolyP P n).coeff e ≠ 0 → 4 ∣ e) ∧
    SupportedIn (jonesPolyP P n) (leLoP P n) (leHiP P n) ∧
    (∀ e, |(jonesPolyP P n).coeff e| ≤ jonesCoeffBoundCrudeP P n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGenericP A P.b n →
      EngineP.jones A P n = eval₂ (Int.castRingHom K) (Units.mk0 A hA ^ (-4 : ℤ)) (jonesQP P n) :=
  ⟨jonesPolyP_exponent_dvd_four P hP hpar n, jonesPolyP_supportedIn_le P hP.1 n, abs_coeff_jonesPolyP_le P n,
    fun _ _ _ A hA hq => jonesP_eq_eval_q P hP hpar n A hA hq⟩

end JonesRec.Recon

#print axioms JonesRec.Recon.coeff_modEq_of_engine_qP
#print axioms JonesRec.Recon.pipeline_sound_qP
#print axioms JonesRec.Recon.jonesQP_supportedIn_crude
#print axioms JonesRec.Recon.abs_coeff_jonesQP_le
#print axioms JonesRec.Recon.pipeline_sound_q_crudeP
#print axioms JonesRec.Recon.pipeline_sound_q_leP
#print axioms JonesRec.Recon.coeff_eq_of_certifiedP
#print axioms JonesRec.Recon.jones_integrality_P
