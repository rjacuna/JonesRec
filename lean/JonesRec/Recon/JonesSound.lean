import JonesRec.Recon.JonesBound
import JonesRec.Recon.Pipeline
import JonesRec.Recon.Specialise

/-!
# Soundness of the modular Jones pipeline for 3-braid knots

`Pipeline.lean` composes per-prime interpolation, Chinese remaindering and the symmetric lift (the steps that
`skein/modjones.py` performs in `interpolate_window` and `crt_lift`), and proves that this chain returns the integer
coefficients of `J_K(N)/[N]` *under one named hypothesis*, `JonesLaurent w n J lo len`:
that the engine's value is an integral Laurent polynomial `J` with exponents in `[lo, lo + len)` which specialises to
the engine at every generic unit of every `GF(p)`.  `Integrality.lean` and `JonesBound.lean` construct that
polynomial, `jonesPoly w n`, and bound it.  This file puts the pieces together.

**`Pipeline.JonesLaurent` is proved here** (`jonesLaurent`), for every 3-braid knot word `w` and colour `n`, with
`J = jonesPoly w n`, `lo = -R` and `len = 2R + 1`, where `R = jonesRadius w n`.  Consequently
`jones_coeff_of_crt_knot` carries no hypothesis about the Jones polynomial itself; what remains are conditions on the
run: distinct primes, at least `2R + 1` distinct engine-generic points per prime (`EngineGeneric` asks
`[k]_A ≠ 0` for `1 ≤ k ≤ 3n + 1`), the Vandermonde solve on the band `[-R, R]`, and `∏ p > 2 · jonesCoeffBound w n`.

**The three final theorems.**
* **Uniform integrality and specialisation** (`jones_integrality`).  For a 3-braid knot word `w` and colour `n`,
  the single integral Laurent polynomial `jonesPoly w n` has exponents in `[-R, R]` and every coefficient of
  absolute value at most `jonesCoeffBound w n = 3^{|w|n²}·16^n`, and at every nonzero engine-generic point `A` of
  every field `K` the engine's value `Engine.jones A w n` is `jonesPoly w n` evaluated at `A`
  (`jones_eq_eval_engine`, `Specialise.lean`).
* **Pipeline soundness** (`pipeline_sound`).  Let `Q` be a candidate integral Laurent polynomial with exponents in
  `[-R, R]`.  Suppose that for each prime `p` of a list of distinct primes it agrees with the engine at more than `2R`
  distinct engine-generic units of `GF(p)`, that `|2 Q_e| < ∏ p` for each of its coefficients, and that
  `2 · jonesCoeffBound w n < ∏ p`.  Then `Q = jonesPoly w n`.  The version with an arbitrary band `[lo, hi]` is
  `pipeline_sound_of_bounds`; it takes a *proof* that the band contains `jonesPoly w n` and a proof of
  `|2 P_e| < ∏ p` for the coefficients of `jonesPoly w n`, so a heuristic band qualifies only once it is proved.
* **The interpolation-and-CRT chain with the proved bounds** (`jones_coeff_of_crt_knot`).  Given distinct primes with
  `∏ p > 2 · jonesCoeffBound w n`, at each prime at least `2R + 1` distinct engine-generic units `q p i` and a
  vector `c p` solving the band Vandermonde system `bandVandermonde (-R) (q p) *ᵥ c p = (engine values)`, the
  symmetric lift of the CRT combination of the `t`-th entries is the coefficient of `A^{-R + t}` in `jonesPoly w n`.

**What this does not certify.**  These are the conditions for a run in the variable `A`.  `skein/modjones.py`
interpolates in `q = A⁻⁴`, so its runs are matched by the `q`-version (`pipeline_sound_q`, `QSound.lean`), not by the
theorems here.  Its point filter excludes `q^k = 1` for `k ≤ max(3N + 3, 4n + 2)`, which covers the orders
`EngineGeneric` asks for, and it interpolates on Le's degree window with its centre, which for a 3-strand knot word
is proved: `[qLo w n, qHi w n]` (`jonesQ_supportedIn_le`, `LeWindow.lean`).  By default it stops as soon as two
successive CRT lifts agree, which no theorem covers, so that output is recorded uncertified.  With `--certify` it
interpolates on `[qLo w n, qHi w n]`, adds primes until `∏ p > 2 · jonesCoeffBoundLin w n` (the bound
`(n + 1)² · 3^{n |w|}` of `CoeffLin.lean`), checks every per-prime interpolant at all its points and the lift against
every residue, and re-checks in Lean the facts about the word and the primes (`IsKnotWord w`, the window, primality,
distinctness, the modulus): these are the hypotheses of `pipeline_sound_sharp` (`SharpSound.lean`), whose companion
`jones_integrality_sharp` sharpens `jones_integrality` below.  The crude band and bound here cost far more: for the
trefoil word `[1, 1, 1, 2]` at `n = 1` the statement here needs at least `65` points in `A` and
`pipeline_sound_sharp` needs `5` in `q`; for the writhe-0 word `[1, -2, 1, -2, 1, -2, 1, -2]` at `n = 10` they need
`4961` and `441` points, and `2 · jonesCoeffBound w n` needs 43 primes just below `2^31` where
`2 · jonesCoeffBoundLin w n` needs 5.

**The mathematics.**  At one prime, the engine's value at a generic unit `g` is `jonesPoly w n` evaluated at `g`
(`jones_zmod_unit`, a restatement for units of `jones_zmod_engine` from `Specialise.lean`).  Two integral Laurent
polynomials supported in `[lo, hi]` that agree at more than `hi - lo` distinct units of `GF(p)` are coefficientwise
congruent mod `p` (Lagrange uniqueness, `coeff_modEq_of_supportedIn_of_eval_eq` from `LaurentInterp.lean`); so a
candidate matching the engine is congruent to `jonesPoly w n` coefficientwise (`coeff_modEq_of_engine`).  Over
pairwise coprime primes, two integers congruent modulo each prime with `|2a|, |2b| < ∏ p` are equal
(`eq_of_modEq_list_abs` with `pairwise_coprime_of_primes`, from `CRT.lean`); the bound `|2 P_e| < ∏ p` for the true
polynomial comes from `abs_coeff_jonesPoly_le`, and the band from `jonesPoly_supportedIn` / `jonesPoly_inBand` (both
in `JonesBound.lean`).

**Sources.**  Mathlib supplies `LaurentPolynomial.ext`, `Units.mk0_val`, `abs_mul` and `abs_two`; everything else
is from the Recon files named above and from `jones_coeff_of_crt` (`Pipeline.lean`), to which `jones_coeff_of_crt_knot`
feeds `jonesLaurent` and the coefficient bound.  New here: `jones_zmod_unit`, `jonesLaurent_of_inBand`,
`jonesLaurent`, `coeff_modEq_of_engine`, `pipeline_sound_of_bounds`, `pipeline_sound`, `jones_coeff_of_crt_knot`
and `jones_integrality`.

**Scope.**  Knots only: `IsKnotWord w` (checked by `decide`, or `decide +kernel` for words longer than about 20
letters) is needed for `jonesPoly w n` to be the engine's value.  The bounds `R` and `jonesCoeffBound` are crude
structural bounds, sufficient but not sharp; the sharper window and bound are in `LeWindow.lean` and `CoeffLin.lean`.
-/

namespace JonesRec.Recon
open JonesRec.TLC LaurentPolynomial
open scoped Matrix

/-- The engine at a generic unit of `GF(p)` is `jonesPoly w n` evaluated there (`jones_zmod_engine` for units). -/
theorem jones_zmod_unit (p : ℕ) [Fact p.Prime] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (g : (ZMod p)ˣ)
    (hq : EngineGeneric (g : ZMod p) n) :
    Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) g (jonesPoly w n) := by
  rw [jones_zmod_engine p w hw n (g : ZMod p) g.ne_zero hq, Units.mk0_val]

/-- Any band containing `jonesPoly w n` makes it a witness of `Pipeline.JonesLaurent`. -/
theorem jonesLaurent_of_inBand (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {lo : ℤ} {len : ℕ}
    (h : InBand (jonesPoly w n) lo len) : JonesLaurent w n (jonesPoly w n) lo len :=
  ⟨h, fun p _ g hg => jones_zmod_unit p w hw n g hg⟩

/-- **`Pipeline.JonesLaurent`, proved**, with the explicit band `[-R, R]`, `R = jonesRadius w n`. -/
theorem jonesLaurent (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) :
    JonesLaurent w n (jonesPoly w n) (-(jonesRadius w n : ℤ)) (2 * jonesRadius w n + 1) :=
  jonesLaurent_of_inBand w hw n (jonesPoly_inBand w n)

/-- **One prime.**  A candidate in the band of `jonesPoly w n` that agrees with the engine at more than
`hi - lo` distinct generic units of `GF(p)` is coefficientwise congruent to `jonesPoly w n` mod `p`. -/
theorem coeff_modEq_of_engine (p : ℕ) [Fact p.Prime] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {lo hi : ℤ}
    (hP : SupportedIn (jonesPoly w n) lo hi) {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q lo hi)
    (s : Finset (ZMod p)ˣ) (hs : hi - lo < s.card) (hgood : ∀ g ∈ s, EngineGeneric (g : ZMod p) n)
    (hval : ∀ g ∈ s, Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) g Q) (e : ℤ) :
    Q.coeff e ≡ (jonesPoly w n).coeff e [ZMOD p] :=
  coeff_modEq_of_supportedIn_of_eval_eq hQ hP s hs
    (fun g hg => (hval g hg).symm.trans (jones_zmod_unit p w hw n g (hgood g hg))) e

/-- **Soundness for any proved band.**  Agreement with the engine at enough generic units mod each of several
distinct primes, plus `|2c| < ∏ p` for both polynomials' coefficients, forces `Q = jonesPoly w n`. -/
theorem pipeline_sound_of_bounds (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {lo hi : ℤ}
    (hP : SupportedIn (jonesPoly w n) lo hi) {Q : ℤ[T;T⁻¹]} (hQ : SupportedIn Q lo hi)
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ) (hs : ∀ p ∈ ps, hi - lo < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) g Q)
    (hQc : ∀ e, |2 * Q.coeff e| < ps.prod) (hPc : ∀ e, |2 * (jonesPoly w n).coeff e| < ps.prod) :
    Q = jonesPoly w n := by
  refine LaurentPolynomial.ext fun e => ?_
  refine eq_of_modEq_list_abs (pairwise_coprime_of_primes hps hnd) (fun p hp => ?_) (hQc e) (hPc e)
  haveI : Fact p.Prime := ⟨hps p hp⟩
  exact coeff_modEq_of_engine p w hw n hP hQ (s p) (hs p hp) (hgood p hp) (hval p hp) e

/-- **Pipeline soundness.**  With the proved band `[-R, R]` and the proved coefficient bound, a candidate that
matches the engine at more than `2R` generic units per prime and has `|2 Q_e| < ∏ p` equals `jonesPoly w n`, once
`2 · jonesCoeffBound w n < ∏ p`. -/
theorem pipeline_sound (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {Q : ℤ[T;T⁻¹]}
    (hQ : SupportedIn Q (-(jonesRadius w n : ℤ)) (jonesRadius w n))
    {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (s : ∀ p : ℕ, Finset (ZMod p)ˣ) (hs : ∀ p ∈ ps, 2 * jonesRadius w n < (s p).card)
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p, EngineGeneric (g : ZMod p) n)
    (hval : ∀ p [Fact p.Prime], p ∈ ps → ∀ g ∈ s p,
      Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) g Q)
    (hQc : ∀ e, |2 * Q.coeff e| < ps.prod) (hM : 2 * jonesCoeffBound w n < ps.prod) :
    Q = jonesPoly w n :=
  pipeline_sound_of_bounds w hw n (jonesPoly_supportedIn w n) hQ hps hnd s
    (fun p hp => by have := hs p hp; omega) hgood hval hQc fun e => by
      rw [abs_mul, abs_two]
      have := abs_coeff_jonesPoly_le w n e
      have hM' : 2 * (jonesCoeffBound w n : ℤ) < ((ps.prod : ℕ) : ℤ) := by exact_mod_cast hM
      linarith

/-- **The interpolation-and-CRT chain, with no integrality hypothesis.**  `Pipeline.jones_coeff_of_crt` with
`jonesLaurent` and the coefficient bound supplied: given at least `2R + 1` distinct engine-generic units per prime,
the band Vandermonde solve per prime, CRT and the symmetric lift return the integer coefficients of `jonesPoly w n`
once `∏ p > 2 · jonesCoeffBound w n`.  These are run conditions in the variable `A`; `skein/modjones.py` works in
`q = A⁻⁴` and its certified runs instantiate `pipeline_sound_q_crude` (`QSound.lean`) instead (see the module
docstring). -/
theorem jones_coeff_of_crt_knot (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hM : 2 * jonesCoeffBound w n < ps.prod)
    (m : ℕ → ℕ) (q : ∀ p, Fin (m p) → (ZMod p)ˣ) (hq : ∀ p ∈ ps, Function.Injective (q p))
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ i, EngineGeneric (q p i : ZMod p) n)
    (hm : ∀ p ∈ ps, 2 * jonesRadius w n + 1 ≤ m p)
    (c : ∀ p, Fin (2 * jonesRadius w n + 1) → ZMod p)
    (hc : ∀ p [Fact p.Prime], p ∈ ps →
      bandVandermonde (-(jonesRadius w n : ℤ)) (q p) *ᵥ c p = fun i => Engine.jones (q p i : ZMod p) w n)
    (t : Fin (2 * jonesRadius w n + 1)) :
    symLift (crtPair (ps.map fun p => ((c p t).val : ℤ)) ps).1 ps.prod =
      (jonesPoly w n).coeff (-(jonesRadius w n : ℤ) + (t : ℕ)) :=
  jones_coeff_of_crt (jonesLaurent w hw n) hps hnd m q hq hgood hm c hc t (by
    rw [abs_mul, abs_two]
    have := abs_coeff_jonesPoly_le w n (-(jonesRadius w n : ℤ) + (t : ℕ))
    have hM' : 2 * (jonesCoeffBound w n : ℤ) < ((ps.prod : ℕ) : ℤ) := by exact_mod_cast hM
    linarith)

/-- **Integrality and specialisation, uniform statement.** For a 3-braid knot word `w` and colour `n`, one
integral Laurent polynomial, with exponents in `[-R, R]` and coefficients bounded by `jonesCoeffBound w n`, gives
the engine's value at every engine-generic nonzero point of every field. -/
theorem jones_integrality (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) :
    SupportedIn (jonesPoly w n) (-(jonesRadius w n : ℤ)) (jonesRadius w n) ∧
    (∀ e, |(jonesPoly w n).coeff e| ≤ jonesCoeffBound w n) ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (A : K) (hA : A ≠ 0), EngineGeneric A n →
      Engine.jones A w n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPoly w n) :=
  ⟨jonesPoly_supportedIn w n, abs_coeff_jonesPoly_le w n, fun _ _ _ A hA hq => jones_eq_eval_engine w hw n A hA hq⟩


end JonesRec.Recon

#print axioms JonesRec.Recon.jones_zmod_unit
#print axioms JonesRec.Recon.jonesLaurent
#print axioms JonesRec.Recon.coeff_modEq_of_engine
#print axioms JonesRec.Recon.pipeline_sound_of_bounds
#print axioms JonesRec.Recon.pipeline_sound
#print axioms JonesRec.Recon.jones_coeff_of_crt_knot
#print axioms JonesRec.Recon.jones_integrality
