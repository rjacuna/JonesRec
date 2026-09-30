import JonesRec.Ore.Sys.ValQ
import JonesRec.Ore.Sys.Local

/-!
# The system route: the finite-orbit gauge (C's step (iv), over `QRat ℚ g`)

Unit C's Theorem 7 moves the ratio `c = c_G = det C_G` of a right factor by a *gauge* `F`,
`c ↦ c σ(F) / F`, until its divisor away from `0` and `∞` is trivial.  On each q-orbit family of places the
divisor of `c` is a finitely supported sequence `n_j = ord_{ρ_j} c` (`ρ_j` the place at the points `β gʲ`), and it is
a coboundary exactly when its total `∑_j n_j` (the *growth*) is `0`: then `F` with `ord_{ρ_j} F = ∑_{i ≥ j} n_i`
works.  Here this is done for all orbits at once, with the valuations `vfam` of `Sys/ValQ.lean` and without choosing
orbit representatives: `fwdProd c v = ∏_{i ≥ 0} v_i(c)` along the forward orbit of the place `v` is the valuation
that the gauge must have at `v`, and `F = ∏_v π_v^{-log fwdProd c v}` over the finitely many places where it is not
`1` (`π_v` a generator of the prime of `v`).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `unif`, `intValuation_unif`, `intValuation_unif_of_ne`: a generator of a height-one prime of `ℚ[X]` is a
  uniformizer there and a unit at every other place.
* `orbitPrime_orbitPrime`, **`vfam_orbitPrime`** (`vfam (orbitPrime B i) j = vfam B (i + j)`), `X_notMem_orbitPrime`,
  `vfam_zero_eq` (`vfam v 0 = onQ g (v.valuation _)`), `onQ_ιQ`: the orbit families re-indexed.
* `prod_range_window`: a product over any range containing the window of a family equals the window product.
* **`eq_C_mul_xQ_zpow`**: a nonzero `c ∈ QRat ℚ g` with valuation `1` at every finite place other than `x` is
  `z xᵉ`.
* **`exists_xQ_pow_mul_eq_poly`**: `r` with valuation `≤ 1` at every finite place other than `x` has `xᴺ r` a
  polynomial (integrality away from `x`; the denominator is a power of `x`).
* **`exists_gauge`** (the gauge): if `c ≠ 0` has, on every orbit family, a window outside of which it is a unit and
  over which its valuations multiply to `1` (the conclusion shape of `growth_zero_vfam`), then there is `F ≠ 0` with
  `c σ(F) / F = z xᵉ`.
-/

namespace JonesRec.Ore.Sys

open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative

/-! ## Uniformizers of `ℚ[X]` -/

section Unif

/-- A generator of the prime ideal of a height-one place of `ℚ[X]`. -/
noncomputable def unif (v : HeightOneSpectrum ℚ[X]) : ℚ[X] := Submodule.IsPrincipal.generator v.asIdeal

lemma span_unif (v : HeightOneSpectrum ℚ[X]) : v.asIdeal = Ideal.span {unif v} :=
  (Ideal.span_singleton_generator v.asIdeal).symm

lemma unif_ne_zero (v : HeightOneSpectrum ℚ[X]) : unif v ≠ 0 := fun h =>
  v.ne_bot (by rw [span_unif v, h, Ideal.span_singleton_eq_bot.2 rfl])

/-- The generator is a uniformizer. -/
lemma intValuation_unif (v : HeightOneSpectrum ℚ[X]) : v.intValuation (unif v) = exp (-1 : ℤ) :=
  v.intValuation_singleton (unif_ne_zero v) (span_unif v)

/-- The generator of `v` lies in `w` only for `w = v`. -/
lemma unif_mem_iff {v w : HeightOneSpectrum ℚ[X]} : unif v ∈ w.asIdeal ↔ w = v := by
  constructor
  · intro h
    have hle : v.asIdeal ≤ w.asIdeal := by
      rw [span_unif v, Ideal.span_le, Set.singleton_subset_iff]; exact h
    exact (HeightOneSpectrum.ext ((HeightOneSpectrum.isMaximal v).eq_of_le w.isPrime.ne_top hle)).symm
  · rintro rfl
    rw [span_unif w]
    exact Ideal.mem_span_singleton_self _

/-- The generator of `v` is a unit at every other place. -/
lemma intValuation_unif_of_ne {v w : HeightOneSpectrum ℚ[X]} (h : w ≠ v) : w.intValuation (unif v) = 1 :=
  HeightOneSpectrum.intValuation_eq_one_iff.2 fun hm => h (unif_mem_iff.1 hm)

/-- The place of an irreducible polynomial. -/
noncomputable def placeOf {f : ℚ[X]} (hf : Irreducible f) : HeightOneSpectrum ℚ[X] where
  asIdeal := Ideal.span {f}
  isPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf.prime
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hf.ne_zero

lemma X_notMem_placeOf {f : ℚ[X]} (hf : Irreducible f) (hX : ¬ X ∣ f) : X ∉ (placeOf hf).asIdeal := by
  intro h
  rw [placeOf, Ideal.mem_span_singleton] at h
  exact hX (hf.dvd_symm irreducible_X h)

/-- **A polynomial that is a unit at every finite place other than `x` is `a xⁿ`.** -/
theorem eq_C_mul_X_pow_of_intValuation {p : ℚ[X]} (hp : p ≠ 0)
    (h : ∀ v : HeightOneSpectrum ℚ[X], X ∉ v.asIdeal → v.intValuation p = 1) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ n : ℕ, p = C a * X ^ n := by
  obtain ⟨q, hpq, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at hpq hq
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hpq; exact hp hpq
  have hu : IsUnit q := by
    by_contra hnu
    obtain ⟨f, hf, hfq⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0
    have hXf : ¬ X ∣ f := fun hX => hq (hX.trans hfq)
    have hmem : p ∈ (placeOf hf).asIdeal := by
      rw [placeOf, Ideal.mem_span_singleton, hpq]; exact Dvd.dvd.mul_left hfq _
    have h1 := h (placeOf hf) (X_notMem_placeOf hf hXf)
    exact (HeightOneSpectrum.intValuation_eq_one_iff.1 h1) hmem
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.1 hu
  exact ⟨a, ha.ne_zero, _, hpq.trans (mul_comm _ _)⟩

end Unif

/-! ## The orbit families re-indexed -/

section Families

variable {g : ℚ}

/-- `onQ g (v.valuation)` of a polynomial is its `v`-adic valuation. -/
lemma onQ_ιQ (v : HeightOneSpectrum ℚ[X]) (p : ℚ[X]) :
    onQ g (v.valuation (RatFunc ℚ)) (ιQ g p) = v.intValuation p := by
  rw [onQ_apply, ιQ_apply, RingEquiv.symm_apply_apply, HeightOneSpectrum.valuation_of_algebraMap]

/-- Index `0` of a family is the base place itself. -/
lemma vfam_zero_eq (hg : g ≠ 0) (v : HeightOneSpectrum ℚ[X]) :
    vfam hg v 0 = onQ g (v.valuation (RatFunc ℚ)) := by
  rw [vfam, orbitPrime_zero]

/-- The `j`-th point of the family of the `i`-th point is the `(i + j)`-th point. -/
lemma orbitPrime_orbitPrime (hg : g ≠ 0) (v : HeightOneSpectrum ℚ[X]) (i j : ℤ) :
    orbitPrime hg (orbitPrime hg v i) j = orbitPrime hg v (i + j) := by
  ext p
  simp only [orbitPrime, Ideal.mem_comap, polyShift_apply]
  rw [comp_comp_CX, zpow_add₀ hg, mul_comm (g ^ j) (g ^ i)]

/-- **Re-indexing**: `vfam (orbitPrime B i) j = vfam B (i + j)`. -/
lemma vfam_orbitPrime (hg : g ≠ 0) (v : HeightOneSpectrum ℚ[X]) (i j : ℤ) :
    vfam hg (orbitPrime hg v i) j = vfam hg v (i + j) := by
  rw [vfam, vfam, orbitPrime_orbitPrime]

/-- The points of a family not containing `x` do not contain `x`. -/
lemma X_notMem_orbitPrime (hg : g ≠ 0) {v : HeightOneSpectrum ℚ[X]} (hX : X ∉ v.asIdeal) (i : ℤ) :
    X ∉ (orbitPrime hg v i).asIdeal := by
  intro h
  simp only [orbitPrime, Ideal.mem_comap, polyShift_apply, X_comp] at h
  apply hX
  have : (X : ℚ[X]) = C (g ^ i)⁻¹ * (C (g ^ i) * X) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (zpow_ne_zero i hg), C_1, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ h

/-- **A window product.**  If `f` is `1` outside `[a, a + w)`, a product over any range `[a', a' + N)` containing
the window is the window product. -/
lemma prod_range_window {M : Type*} [CommMonoid M] (f : ℤ → M) (a : ℤ) (w : ℕ)
    (hf : ∀ j, (j < a ∨ a + w ≤ j) → f j = 1) (a' : ℤ) (N : ℕ) (ha : a' ≤ a) (hN : a + w ≤ a' + N) :
    ∏ t ∈ Finset.range N, f (a' + t) = ∏ t ∈ Finset.range w, f (a + t) := by
  set l := (a - a').toNat with hl
  have hl' : (l : ℤ) = a - a' := Int.toNat_of_nonneg (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, N = l + w + r := ⟨N - (l + w), by omega⟩
  rw [hr, Finset.prod_range_add, Finset.prod_range_add]
  have h1 : ∏ t ∈ Finset.range l, f (a' + t) = 1 :=
    Finset.prod_eq_one fun t ht => hf _ (Or.inl (by have := Finset.mem_range.1 ht; omega))
  have h3 : ∏ t ∈ Finset.range r, f (a' + ((l + w + t : ℕ) : ℤ)) = 1 :=
    Finset.prod_eq_one fun t _ => hf _ (Or.inr (by push_cast; omega))
  rw [h1, h3, one_mul, mul_one]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 1
  push_cast
  omega

end Families

/-! ## `c = z xᵉ` and integrality away from `x` -/

section Global

variable {g : ℚ}

/-- The valuation of `c` at a place, through `num / denom`. -/
lemma onQ_valuation_eq (v : HeightOneSpectrum ℚ[X]) (c : QRat ℚ g) :
    onQ g (v.valuation (RatFunc ℚ)) c =
      v.intValuation (toRat c).num / v.intValuation (toRat c).denom := by
  rw [onQ_apply, ← RatFunc.num_div_denom ((QRat.ofRat g).symm c), map_div₀,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]

/-- `num` and `denom` are not both in a prime. -/
lemma not_both_mem (v : HeightOneSpectrum ℚ[X]) (r : RatFunc ℚ) :
    ¬ (r.num ∈ v.asIdeal ∧ r.denom ∈ v.asIdeal) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom r
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

lemma intValuation_lt_one_of_mem {v : HeightOneSpectrum ℚ[X]} {p : ℚ[X]} (h : p ∈ v.asIdeal) :
    v.intValuation p < 1 := (HeightOneSpectrum.intValuation_lt_one_iff_mem v p).2 h

/-- `ιQ (C a * X ^ n) = a xⁿ`. -/
lemma ιQ_C_mul_X_pow (a : ℚ) (n : ℕ) :
    ιQ g (C a * X ^ n) = algebraMap ℚ (QRat ℚ g) a * xQ ^ n := by
  rw [map_mul, map_pow]; rfl

/-- **A unit at every finite place other than `x` is `z xᵉ`.** -/
theorem eq_C_mul_xQ_zpow {c : QRat ℚ g} (hc : c ≠ 0)
    (h : ∀ v : HeightOneSpectrum ℚ[X], X ∉ v.asIdeal → onQ g (v.valuation (RatFunc ℚ)) c = 1) :
    ∃ z : ℚ, ∃ e : ℤ, c = algebraMap ℚ (QRat ℚ g) z * xQ ^ e := by
  set r := toRat c with hr
  have hr0 : r ≠ 0 := toRat_ne_zero hc
  have hn0 : r.num ≠ 0 := RatFunc.num_ne_zero hr0
  have hd0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have both : ∀ v : HeightOneSpectrum ℚ[X], X ∉ v.asIdeal →
      v.intValuation r.num = 1 ∧ v.intValuation r.denom = 1 := by
    intro v hv
    have e := h v hv
    rw [onQ_valuation_eq] at e
    have hdv : v.intValuation r.denom ≠ 0 := v.intValuation_ne_zero _ hd0
    have e' : v.intValuation r.num = v.intValuation r.denom := by
      rw [div_eq_one_iff_eq hdv] at e; exact e
    by_cases hn : r.num ∈ v.asIdeal
    · have hd : r.denom ∉ v.asIdeal := fun hd => not_both_mem v r ⟨hn, hd⟩
      have := HeightOneSpectrum.intValuation_eq_one_iff.2 hd
      exact ⟨e'.trans this, this⟩
    · have := HeightOneSpectrum.intValuation_eq_one_iff.2 hn
      exact ⟨this, e'.symm.trans this⟩
  obtain ⟨a, ha, i, hi⟩ := eq_C_mul_X_pow_of_intValuation hn0 fun v hv => (both v hv).1
  obtain ⟨b, hb, j, hj⟩ := eq_C_mul_X_pow_of_intValuation hd0 fun v hv => (both v hv).2
  refine ⟨a / b, (i : ℤ) - j, ?_⟩
  rw [eq_ιQ_num_div_denom c, ← hr, hi, hj, ιQ_C_mul_X_pow, ιQ_C_mul_X_pow, zpow_sub₀ xQ_ne_zero, zpow_natCast,
    zpow_natCast, map_div₀]
  have hb' : algebraMap ℚ (QRat ℚ g) b ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ (QRat ℚ g)).injective).2 hb
  have hx : (xQ : QRat ℚ g) ^ j ≠ 0 := pow_ne_zero _ xQ_ne_zero
  field_simp

/-- **Integrality away from `x`.**  If `r` has valuation `≤ 1` at every finite place other than `x`, its denominator
is a power of `x`: `xᴺ r` is a polynomial. -/
theorem exists_xQ_pow_mul_eq_poly {r : QRat ℚ g}
    (h : ∀ v : HeightOneSpectrum ℚ[X], X ∉ v.asIdeal → onQ g (v.valuation (RatFunc ℚ)) r ≤ 1) :
    ∃ N : ℕ, ∃ p : ℚ[X], xQ ^ N * r = ιQ g p := by
  by_cases hr : r = 0
  · exact ⟨0, 0, by rw [hr, mul_zero, map_zero]⟩
  set s := toRat r with hs
  have hd0 : s.denom ≠ 0 := RatFunc.denom_ne_zero s
  have hden : ∀ v : HeightOneSpectrum ℚ[X], X ∉ v.asIdeal → v.intValuation s.denom = 1 := by
    intro v hv
    refine HeightOneSpectrum.intValuation_eq_one_iff.2 fun hd => ?_
    have hn : s.num ∉ v.asIdeal := fun hn => not_both_mem v s ⟨hn, hd⟩
    have e := h v hv
    rw [onQ_valuation_eq, HeightOneSpectrum.intValuation_eq_one_iff.2 hn] at e
    have hlt := intValuation_lt_one_of_mem hd
    have hpos : (0 : ℤᵐ⁰) < v.intValuation s.denom := zero_lt_iff.2 (v.intValuation_ne_zero _ hd0)
    rw [div_le_one₀ hpos] at e
    exact absurd (lt_of_le_of_lt e hlt) (lt_irrefl _)
  obtain ⟨b, hb, j, hj⟩ := eq_C_mul_X_pow_of_intValuation hd0 hden
  refine ⟨j, C b⁻¹ * s.num, ?_⟩
  rw [eq_ιQ_num_div_denom r, ← hs, hj, ιQ_C_mul_X_pow, map_mul]
  have hb' : algebraMap ℚ (QRat ℚ g) b ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ (QRat ℚ g)).injective).2 hb
  have hx : (xQ : QRat ℚ g) ^ j ≠ 0 := pow_ne_zero _ xQ_ne_zero
  rw [show ιQ g (C b⁻¹) = (algebraMap ℚ (QRat ℚ g) b)⁻¹ by rw [← map_inv₀]; rfl]
  field_simp

end Global

/-! ## The gauge -/

section Gauge

variable {g : ℚ}

/-- `∏_{i ≥ 0} v_i(c)` along the forward orbit of the place `v` (a finite product when `c ≠ 0`). -/
noncomputable def fwdProd (hg : g ≠ 0) (c : QRat ℚ g) (v : HeightOneSpectrum ℚ[X]) : ℤᵐ⁰ :=
  ∏ᶠ i : ℕ, vfam hg v i c

lemma fwdProd_eq (hg : g ≠ 0) (c : QRat ℚ g) (v : HeightOneSpectrum ℚ[X]) {N : ℕ}
    (hN : ∀ i : ℕ, N ≤ i → vfam hg v i c = 1) :
    fwdProd hg c v = ∏ i ∈ Finset.range N, vfam hg v i c := by
  refine finprod_eq_prod_of_mulSupport_subset _ fun i hi => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hle
  exact hi (hN i (by omega))

/-- **The gauge.**  If `c ≠ 0` has, on the orbit family of every finite place other than `x`, a window outside of
which it is a unit and over which its valuations multiply to `1` (growth `0`), then `c σ(F) / F = z xᵉ` for some
`F ≠ 0`. -/
theorem exists_gauge (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {c : QRat ℚ g} (hc : c ≠ 0)
    (hgr : ∀ P₀ : HeightOneSpectrum ℚ[X], X ∉ P₀.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j < a ∨ a + w ≤ j) → vfam hg.1 P₀ j c = 1) ∧ ∏ i ∈ Finset.range w, vfam hg.1 P₀ (a + i) c = 1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧ ∃ z : ℚ, ∃ e : ℤ, c * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e := by
  classical
  have hg0 := hg.1
  choose! A W hA using hgr
  set Φ := fwdProd hg0 c with hΦ
  -- `Φ v` as a finite product
  have hΦN : ∀ v, X ∉ v.asIdeal → ∀ N : ℕ, A v + W v ≤ N →
      Φ v = ∏ i ∈ Finset.range N, vfam hg0 v i c := fun v hv N hN =>
    fwdProd_eq hg0 c v fun i hi => (hA v hv).1 i (Or.inr (by omega))
  have hΦ0 : ∀ v, X ∉ v.asIdeal → Φ v ≠ 0 := by
    intro v hv
    rw [hΦN v hv (A v + W v).toNat (Int.self_le_toNat _)]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (Valuation.ne_zero_iff _).2 hc
  -- the key identity `Φ v = v(c) Φ(σ v)`
  have hkey : ∀ v, X ∉ v.asIdeal → Φ v = vfam hg0 v 0 c * Φ (orbitPrime hg0 v 1) := by
    intro v hv
    set N := (A v + W v).toNat
    have hN : A v + W v ≤ N := Int.self_le_toNat _
    rw [hΦN v hv (N + 1) (by push_cast; omega), Finset.prod_range_succ']
    have h1 : Φ (orbitPrime hg0 v 1) = ∏ i ∈ Finset.range N, vfam hg0 v ((i + 1 : ℕ) : ℤ) c := by
      rw [hΦ, fwdProd_eq hg0 c _ (N := N) fun i hi => by
        rw [vfam_orbitPrime]; exact (hA v hv).1 _ (Or.inr (by omega))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [vfam_orbitPrime]; congr 2; push_cast; ring
    rw [h1, mul_comm, Nat.cast_zero]
  -- the places where `c` is not a unit: finitely many
  set T : Set (HeightOneSpectrum ℚ[X]) := {ρ | X ∉ ρ.asIdeal ∧ vfam hg0 ρ 0 c ≠ 1} with hT
  have hTfin : T.Finite := by
    have hn : (toRat c).num ≠ 0 := RatFunc.num_ne_zero (toRat_ne_zero hc)
    have hd : (toRat c).denom ≠ 0 := RatFunc.denom_ne_zero _
    refine ((Ideal.finite_factors (I := Ideal.span {(toRat c).num}) (by simpa using hn)).union
      (Ideal.finite_factors (I := Ideal.span {(toRat c).denom}) (by simpa using hd))).subset ?_
    intro ρ hρ
    simp only [Set.mem_union, Set.mem_setOf_eq, Ideal.dvd_span_singleton]
    by_contra hno
    push Not at hno
    apply hρ.2
    rw [vfam_zero_eq, onQ_valuation_eq, HeightOneSpectrum.intValuation_eq_one_iff.2 hno.1,
      HeightOneSpectrum.intValuation_eq_one_iff.2 hno.2, div_one]
  -- the places where the gauge is not a unit: finitely many
  set S : Set (HeightOneSpectrum ℚ[X]) := {v | X ∉ v.asIdeal ∧ Φ v ≠ 1} with hS
  have hSfin : S.Finite := by
    refine (hTfin.biUnion fun ρ _ =>
      (Set.finite_Iio (-(A ρ)).toNat).image fun i : ℕ => orbitPrime hg0 ρ (-(i : ℤ))).subset ?_
    rintro v ⟨hv, hΦv⟩
    set N := (A v + W v).toNat
    obtain ⟨i, hi, hvi⟩ : ∃ i ∈ Finset.range N, vfam hg0 v i c ≠ 1 := by
      by_contra hno
      push Not at hno
      exact hΦv (by rw [hΦN v hv N (Int.self_le_toNat _)]; exact Finset.prod_eq_one hno)
    set ρ := orbitPrime hg0 v i with hρ
    have hρX : X ∉ ρ.asIdeal := X_notMem_orbitPrime hg0 hv i
    have hvρ : v = orbitPrime hg0 ρ (-(i : ℤ)) := by
      rw [hρ, orbitPrime_orbitPrime, add_neg_cancel, orbitPrime_zero]
    have hρT : ρ ∈ T := ⟨hρX, by rw [hρ, vfam_orbitPrime, add_zero]; exact hvi⟩
    refine Set.mem_biUnion hρT ⟨i, ?_, hvρ.symm⟩
    rw [Set.mem_Iio]
    by_contra hle
    have hle' : -(i : ℤ) ≤ A ρ := by omega
    apply hΦv
    -- `Φ v` is a product over a range containing the whole window of `ρ`
    set N' := (A ρ + W ρ + i).toNat
    have hN' : A ρ + W ρ + i ≤ N' := Int.self_le_toNat _
    have hrel : ∀ j : ℤ, vfam hg0 v j c = vfam hg0 ρ (-(i : ℤ) + j) c := fun j => by
      rw [hvρ, vfam_orbitPrime]
    have hΦv' : Φ v = ∏ j ∈ Finset.range N', vfam hg0 v j c :=
      fwdProd_eq hg0 c v fun j hj => by rw [hrel]; exact (hA ρ hρX).1 _ (Or.inr (by omega))
    have hwin := prod_range_window (fun j => vfam hg0 ρ j c) (A ρ) (W ρ) (hA ρ hρX).1 (-(i : ℤ)) N' hle'
      (by omega)
    rw [hΦv', Finset.prod_congr rfl fun (j : ℕ) _ => hrel (j : ℤ), hwin]
    exact (hA ρ hρX).2
  -- the gauge
  set Sf := hSfin.toFinset
  set F : QRat ℚ g := ∏ v ∈ Sf, ιQ g (unif v) ^ (-(log (Φ v))) with hF
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (ιQ_ne_zero (unif_ne_zero v))
  have hVF : ∀ w, X ∉ w.asIdeal → vfam hg0 w 0 F = Φ w := by
    intro w hw
    rw [vfam_zero_eq, hF, map_prod]
    simp only [map_zpow₀, onQ_ιQ]
    by_cases hwS : w ∈ Sf
    · rw [Finset.prod_eq_single_of_mem w hwS fun v _ hvw => by rw [intValuation_unif_of_ne (Ne.symm hvw), one_zpow],
        intValuation_unif, ← exp_zsmul, smul_eq_mul, neg_mul_neg, mul_one, exp_log (hΦ0 w hw)]
    · rw [Finset.prod_eq_one fun v hv => by
        rw [intValuation_unif_of_ne fun h => hwS (by rw [h]; exact hv), one_zpow]]
      have : w ∉ S := fun h => hwS ((Set.Finite.mem_toFinset hSfin).2 h)
      simp only [hS, Set.mem_setOf_eq, not_and, not_not] at this
      exact (this hw).symm
  have hσF : σF F ≠ 0 := σF_ne_zero hF0
  refine ⟨F, hF0, eq_C_mul_xQ_zpow (div_ne_zero (mul_ne_zero hc hσF) hF0) fun w hw => ?_⟩
  have hshift : vfam hg0 w 0 (σF F) = Φ (orbitPrime hg0 w 1) := by
    rw [vfam_shift hg0 w 0 F, ← hVF _ (X_notMem_orbitPrime hg0 hw 1), vfam_orbitPrime, add_zero, zero_add]
  rw [← vfam_zero_eq hg0, map_div₀, Valuation.map_mul, hshift, hVF w hw, ← hkey w hw, div_self (hΦ0 w hw)]

end Gauge

end JonesRec.Ore.Sys
