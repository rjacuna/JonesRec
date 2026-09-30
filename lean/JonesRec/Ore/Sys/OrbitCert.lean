import JonesRec.Ore.Sys.Gauge

/-!
# The system route: the certified orbit decomposition and the finite-orbit normal form (`FinOrbitNF`)

This closes the gap of the L7 pilots that no pilot proved (CRIT §1.3, M1): the finite-orbit normal form of the ratio
`c_G = det C_G` and the Plücker vector `pl_G` of a right factor `G` of `P` — a gauge `F` with `c_G σ(F) / F = z xᵉ`
and `D · pl_G / F` without poles at finite nonzero points — for operators whose orbit data are all unimodular (every
certificate of the corpus).  It is C's Theorem 7, steps (ii)–(iv), with E.md's corrections: crude Cauchy–Binet pole
bounds and window unimodularity from the certificate's polynomial check (`Sys/OrbitVal.lean`, `Sys/ValQ.lean`), no
Smith theory, no Lemma 2 (regularity outside the windows comes from the far-away argument), and the gauge of
`Sys/Gauge.lean`.

**The certificate** (`OrbitCertQ`), per orbit `o : ι`: a canonical polynomial `can o` — **irreducible**, monic, and
normalised, `1 ≤ |can(0)| < |g|^deg` (CRIT §2.2, M2: without irreducibility the windows can be wrong); the window
`[a o, a o + w o)`; the orders `o0 o t`, `on o t` of `r₀`, `rₙ` at its points
`π_{o, a o + t} = ptPoly g (can o) (a o + t)` (`π_j(x) = g^{j deg} can(x / gʲ)`, the monic polynomial with the roots
`β gʲ`), given by the factorisations `r₀ = c₀ xᵉ⁰ ∏ π^{o0}`, `rₙ = cₙ xᵉⁿ ∏ π^{on}`; `∑ o0 = ∑ on` per orbit; and the
unimodularity check `π_a^{∑ on} ∣ Φ₀` (every entry of `Φ₀ = C₀(x) C₀(gx) ⋯ C₀(g^{w-1}x)`, `DCurvGlue.Phi0`).
Distinct orbits have distinct `can`s.  The crude pole bound at the point `t` of an orbit is
`poleB t = min (∑_{l<t} on l, ∑_{t ≤ l < w} o0 l)` (`mincert_check.pole_bounds` at growth `0`), and
`Dcrude = ∏_o ∏_t π_{o, a o + t}^{poleB t}` (MINCERT's `D`).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* **`finOrbit_core`**: the valuation-level statement.  If on the orbit family of every finite place `ρ ≠ x` (seen as
  the point `i` of a family with base `B`) `p₀`, `pₙ` are units outside a window `[a, a + w)`, the window's transfer is
  unimodular, and at an interior point `D` compensates one of the two crude pole bounds, then every nonzero solution
  `(c, u)` of the `s`-th exterior power of the companion system has a gauge `F`:
  `c σ(F) / F = z xᵉ` and `xᴺ D u_I / F` is a polynomial.
* `ptPoly`, `ptPoly_monic`, `ptPoly_irreducible`, `ptPoly_coeff_zero`, `ptPoly_natDegree`, `ptPoly_mem_orbitPrime`,
  `placeOf_eq_of_mem`, `intValuation_irreducible`, **`orbitPrime_placeOf_inj`** (orbit separation from irreducible,
  normalised canonical polynomials), `eq_zero_of_normalized`.
* `OrbitCertQ`, `poleB`, `Dcrude`.
* **`finOrbit_of_orbitCert`**: `FinOrbitNF` unfolded at growth `0`, for a right factor `G` of exact order `k` of `P`
  (exact order `n ≥ 1`, polynomial coefficients `rb`) with an `OrbitCertQ`:
  `∃ F ≠ 0, (∃ z e, det C_G · σ(F) / F = z xᵉ) ∧ ∀ I, ∃ N p, xᴺ (Dcrude · pl_G(I) / F) = p`.

Not covered (and rejected by the certificate theorem, never accepted): orbits with a non-unimodular window (growth
`≠ 0`); the corpus has none.
-/

namespace JonesRec.Ore.Sys

open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative

/-! ## The valuation-level statement -/

section Core

variable {g : ℚ}

lemma vfam_ιQ (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X]) (j : ℤ) (p : ℚ[X]) :
    vfam hg B j (ιQ g p) = (orbitPrime hg B j).intValuation p := by
  rw [vfam, onQ_ιQ]

/-- `z xᵉ` is a unit on every orbit family other than that of `0`. -/
lemma vfam_const_mul_xQ_zpow (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X]) (hX : X ∉ B.asIdeal) (j : ℤ) {z : ℚ}
    (hz : z ≠ 0) (e : ℤ) : vfam hg B j (algebraMap ℚ (QRat ℚ g) z * xQ ^ e) = 1 := by
  rw [Valuation.map_mul, map_zpow₀]
  have h1 : vfam hg B j (algebraMap ℚ (QRat ℚ g) z) = 1 := by
    rw [QRat.algebraMap_eq]; exact vfam_const hg B j hz
  have h2 : vfam hg B j (xQ : QRat ℚ g) = 1 := by
    have := vfam_X hg B hX j
    rwa [show QRat.ofRat g RatFunc.X = (xQ : QRat ℚ g) by rw [xQ, ιQ_apply, RatFunc.algebraMap_X]] at this
  rw [h1, h2, one_zpow, one_mul]

/-- **The finite-orbit normal form, valuation-level.**  Every finite place `ρ ≠ x` is the point `i` of an orbit family
with base `B` on which `p₀`, `pₙ` are units outside a window `[a, a + w)` whose transfer `dmat P (m + 1) w` is
unimodular, and if `ρ` is an interior point `a + t` of the window, `D` compensates one of the two crude pole bounds
there.  Then a nonzero solution `(c, u)` of the `s`-th exterior power of the companion system has a gauge. -/
theorem finOrbit_core (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {P : Dg g} {m s : ℕ} (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) {c : QRat ℚ g} (hc : c ≠ 0)
    {u : Incr s (m + 1) → QRat ℚ g} (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) (D : ℚ[X])
    (hfam : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal → ∃ B : HeightOneSpectrum ℚ[X], ∃ i a : ℤ, ∃ w : ℕ,
      X ∉ B.asIdeal ∧ ρ = orbitPrime hg.1 B i ∧
      (∀ j, (j < a ∨ a + w ≤ j) → vfam hg.1 B j (P.coeff 0) = 1 ∧ vfam hg.1 B j (P.coeff (m + 1)) = 1) ∧
      Unimod (vfam hg.1 B a) (dmat P (m + 1) w) ∧
      ∀ t : ℕ, i = a + t → 0 < t → t < w →
        vfam hg.1 B i (ιQ g D) * ∏ l ∈ Finset.range t, (vfam hg.1 B (a + l) (P.coeff (m + 1)))⁻¹ ≤ 1 ∨
        vfam hg.1 B i (ιQ g D) * ∏ l ∈ Finset.range (w - t), (vfam hg.1 B (a + w - 1 - l) (P.coeff 0))⁻¹ ≤ 1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧ (∃ z : ℚ, ∃ e : ℤ, c * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e) ∧
      ∀ I, ∃ N : ℕ, ∃ p : ℚ[X], xQ ^ N * (ιQ g D * u I / F) = ιQ g p := by
  have hg0 := hg.1
  -- growth `0` of `c` on every family (window unimodularity)
  have hgr : ∀ P₀ : HeightOneSpectrum ℚ[X], X ∉ P₀.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j < a ∨ a + w ≤ j) → vfam hg0 P₀ j c = 1) ∧ ∏ l ∈ Finset.range w, vfam hg0 P₀ (a + l) c = 1 := by
    intro P₀ hP₀
    obtain ⟨B, i, a, w, hB, rfl, hout, hU, -⟩ := hfam P₀ hP₀
    obtain ⟨a', w', -, -, hca, hprod⟩ := growth_zero_vfam hg B hB hP h0 hn hc a (a + w - 1)
      (fun j hj => hout j (by omega)) w (by ring) hU hsol hu
    refine ⟨a' - i, w', fun j hj => ?_, ?_⟩
    · rw [vfam_orbitPrime]; exact hca _ (by omega)
    · rw [← hprod]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [vfam_orbitPrime, show i + (a' - i + (l : ℤ)) = a' + l by ring]
  obtain ⟨F, hF0, z, e, hFeq⟩ := exists_gauge hg hc hgr
  have hσ : σF F ≠ 0 := σF_ne_zero hF0
  have hc'0 : algebraMap ℚ (QRat ℚ g) z * xQ ^ e ≠ 0 := by
    rw [← hFeq]; exact div_ne_zero (mul_ne_zero hc hσ) hF0
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hc'0
    exact hc'0 rfl
  -- the gauged solution `(z xᵉ, u / F)`
  set c' := algebraMap ℚ (QRat ℚ g) z * xQ ^ e with hc'
  set u' : Incr s (m + 1) → QRat ℚ g := fun I => u I / F with hu'
  have hsol' : IsSol P (m + 1) s c' u' := by
    intro J
    simp only [hu', map_div₀]
    rw [← hFeq]
    calc ∑ I, u I / F * wedgeMat (comp P (m + 1)) s I J
        = (∑ I, u I * wedgeMat (comp P (m + 1)) s I J) / F := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun I _ => div_mul_eq_mul_div _ _ _
      _ = c * σF (u J) / F := by rw [hsol J]
      _ = c * σF F / F * (σF (u J) / σF F) := by field_simp
  have hu'0 : ∃ I, u' I ≠ 0 := by
    obtain ⟨I, hI⟩ := hu
    exact ⟨I, div_ne_zero hI hF0⟩
  have hc'unit : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∀ j, vfam hg0 B j c' = 1 :=
    fun B hB j => vfam_const_mul_xQ_zpow hg0 B hB j hz e
  refine ⟨F, hF0, ⟨z, e, hFeq⟩, fun I => exists_xQ_pow_mul_eq_poly fun ρ hρ => ?_⟩
  rw [← vfam_zero_eq hg0, show ιQ g D * u I / F = ιQ g D * u' I by rw [hu', mul_div_assoc]]
  obtain ⟨B, i, a, w, hB, rfl, hout, hU, hpole⟩ := hfam ρ hρ
  rw [vfam_orbitPrime, add_zero, Valuation.map_mul]
  have hD1 : vfam hg0 B i (ιQ g D) ≤ 1 := by rw [ιQ_apply]; exact vfam_poly_le_one hg0 B i D
  have hout3 : ∀ j, (j < a ∨ a + w - 1 < j) → vfam hg0 B j (P.coeff 0) = 1 ∧
      vfam hg0 B j (P.coeff (m + 1)) = 1 ∧ vfam hg0 B j c' = 1 := fun j hj =>
    ⟨(hout j (by omega)).1, (hout j (by omega)).2, hc'unit B hB j⟩
  have hd := orbitData_vfam hg0 B hP h0 hn hc'0 a (a + w - 1) hout3
  obtain ⟨M, hM⟩ := hfin_vfam hg B hB u'
  have hle := le_nv (vfam hg0 B i) u' I
  by_cases hia : i ≤ a
  · have h1 := nv_eq_one_of_le hd hsol' hu'0 hM i hia
    calc vfam hg0 B i (ιQ g D) * vfam hg0 B i (u' I) ≤ 1 * 1 := mul_le_mul' hD1 (hle.trans h1.le)
      _ = 1 := one_mul 1
  by_cases hib : a + w - 1 + 1 ≤ i
  · have h1 := nv_eq_one_of_ge hd hsol' hu'0 hM i hib
    calc vfam hg0 B i (ιQ g D) * vfam hg0 B i (u' I) ≤ 1 * 1 := mul_le_mul' hD1 (hle.trans h1.le)
      _ = 1 := one_mul 1
  -- an interior point `i = a + t` of the window
  obtain ⟨t, ht⟩ : ∃ t : ℕ, i = a + t := ⟨(i - a).toNat, by omega⟩
  rcases hpole t ht (by omega) (by omega) with hL | hR
  · have h1 := (pole_bounds_vfam hg B hB hP h0 hn hc'0 a (a + w - 1) hout3 hsol' hu'0 t).1
    rw [Finset.prod_eq_one fun l _ => hc'unit B hB _, one_mul, ← ht] at h1
    exact le_trans (mul_le_mul_right (hle.trans h1) _) hL
  · have h2 := (pole_bounds_vfam hg B hB hP h0 hn hc'0 a (a + w - 1) hout3 hsol' hu'0 (w - t)).2
    rw [show a + (w : ℤ) - 1 + 1 - ((w - t : ℕ) : ℤ) = i by omega,
      Finset.prod_congr rfl fun l _ => by rw [hc'unit B hB _, one_mul]] at h2
    exact le_trans (mul_le_mul_right (hle.trans h2) _) hR

end Core

/-! ## The points of a certified orbit -/

section Points

variable {g : ℚ}

/-- `π_j(x) = g^{j deg} can(x / gʲ)`: for monic `can` with roots `β`, the monic polynomial with the roots `β gʲ`
(S8's `pointPoly`, with `can` a polynomial instead of a coefficient list). -/
noncomputable def ptPoly (g : ℚ) (can : ℚ[X]) (j : ℤ) : ℚ[X] :=
  C (g ^ (j * (can.natDegree : ℤ))) * can.comp (C (g ^ (-j)) * X)

lemma ptPoly_zero (can : ℚ[X]) : ptPoly g can 0 = can := by
  simp [ptPoly]

lemma ptPoly_coeff_zero (can : ℚ[X]) (j : ℤ) :
    (ptPoly g can j).coeff 0 = g ^ (j * (can.natDegree : ℤ)) * can.coeff 0 := by
  rw [ptPoly, coeff_C_mul, comp_C_mul_X_coeff, pow_zero, mul_one]

lemma ptPoly_natDegree (hg : g ≠ 0) (can : ℚ[X]) (j : ℤ) : (ptPoly g can j).natDegree = can.natDegree := by
  rw [ptPoly, natDegree_C_mul (zpow_ne_zero _ hg), natDegree_comp_C_mul_X (zpow_ne_zero _ hg)]

lemma ptPoly_monic (hg : g ≠ 0) {can : ℚ[X]} (hm : can.Monic) (j : ℤ) : (ptPoly g can j).Monic := by
  rw [Monic, ptPoly, leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 (zpow_ne_zero _ hg)),
    leadingCoeff_comp_C_mul_X (zpow_ne_zero _ hg), hm.leadingCoeff, one_mul, ← zpow_natCast, ← zpow_mul,
    ← zpow_add₀ hg, show j * (can.natDegree : ℤ) + -j * (can.natDegree : ℤ) = 0 by ring, zpow_zero]

lemma ptPoly_irreducible (hg : g ≠ 0) {can : ℚ[X]} (h : Irreducible can) (j : ℤ) :
    Irreducible (ptPoly g can j) := by
  rw [ptPoly, irreducible_isUnit_mul (isUnit_C.2 (isUnit_iff_ne_zero.2 (zpow_ne_zero _ hg))),
    ← polyShift_apply ℚ (g ^ (-j)) (zpow_ne_zero _ hg)]
  exact (MulEquiv.irreducible_iff (polyShift ℚ (g ^ (-j)) (zpow_ne_zero _ hg))).2 h

lemma ptPoly_mem_orbitPrime (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X]) {can : ℚ[X]} (hc : can ∈ B.asIdeal)
    (j : ℤ) : ptPoly g can j ∈ (orbitPrime hg B j).asIdeal := by
  rw [ptPoly, zpow_neg]
  exact Ideal.mul_mem_left _ _ (comp_mem_orbitPrime hg B hc j)

/-- A place containing an irreducible polynomial is its place. -/
lemma placeOf_eq_of_mem {f : ℚ[X]} (hf : Irreducible f) {ρ : HeightOneSpectrum ℚ[X]} (h : f ∈ ρ.asIdeal) :
    ρ = placeOf hf := by
  have hle : (placeOf hf).asIdeal ≤ ρ.asIdeal := by
    rw [placeOf, Ideal.span_le, Set.singleton_subset_iff]; exact h
  exact (HeightOneSpectrum.ext ((HeightOneSpectrum.isMaximal (placeOf hf)).eq_of_le ρ.isPrime.ne_top hle)).symm

open Classical in
/-- The valuations of an irreducible polynomial: `exp (-1)` at its place, `1` elsewhere. -/
lemma intValuation_irreducible {f : ℚ[X]} (hf : Irreducible f) (ρ : HeightOneSpectrum ℚ[X]) :
    ρ.intValuation f = if ρ = placeOf hf then exp (-1 : ℤ) else 1 := by
  split_ifs with h
  · subst h; exact (placeOf hf).intValuation_singleton hf.ne_zero rfl
  · exact HeightOneSpectrum.intValuation_eq_one_iff.2 fun hm => h (placeOf_eq_of_mem hf hm)

/-- The `j`-th point of the family of `can` is the place of `ptPoly can j`. -/
lemma orbitPrime_placeOf (hg : g ≠ 0) {can : ℚ[X]} (hc : Irreducible can) (j : ℤ) :
    orbitPrime hg (placeOf hc) j = placeOf (ptPoly_irreducible hg hc j) :=
  placeOf_eq_of_mem _ (ptPoly_mem_orbitPrime hg _ (Ideal.mem_span_singleton_self can) j)

/-- **Normalisation pins the exponent**: `1 ≤ |x|, |y| < |g|^d` and `x = g^{k d} y` force `k = 0`. -/
lemma eq_zero_of_normalized (hg1 : 1 < |g|) {d : ℕ} {x y : ℚ} (hx : 1 ≤ |x| ∧ |x| < |g| ^ d)
    (hy : 1 ≤ |y| ∧ |y| < |g| ^ d) {k : ℤ} (h : x = g ^ (k * (d : ℤ)) * y) : k = 0 := by
  have hG0 : (0 : ℚ) < |g| := lt_trans zero_lt_one hg1
  have habs : |x| = |g| ^ (k * (d : ℤ)) * |y| := by rw [h, abs_mul, abs_zpow]
  have hGd : |g| ^ d = |g| ^ (d : ℤ) := (zpow_natCast _ _).symm
  by_contra hk
  rcases lt_or_gt_of_ne hk with hk | hk
  · have hkd : k * (d : ℤ) ≤ -(d : ℤ) := by nlinarith
    have hle : |g| ^ (k * (d : ℤ)) ≤ |g| ^ (-(d : ℤ)) := zpow_le_zpow_right₀ hg1.le hkd
    have hpos : (0 : ℚ) < |g| ^ (d : ℤ) := zpow_pos hG0 _
    have h1 : |x| < 1 := by
      calc |x| = |g| ^ (k * (d : ℤ)) * |y| := habs
        _ ≤ |g| ^ (-(d : ℤ)) * |y| := mul_le_mul_of_nonneg_right hle (abs_nonneg y)
        _ < |g| ^ (-(d : ℤ)) * |g| ^ (d : ℤ) := by
          rw [← hGd]; exact mul_lt_mul_of_pos_left hy.2 (zpow_pos hG0 _)
        _ = 1 := by rw [← zpow_add₀ hG0.ne', neg_add_cancel, zpow_zero]
    linarith [hx.1]
  · have hkd : (d : ℤ) ≤ k * (d : ℤ) := by nlinarith
    have hle : |g| ^ (d : ℤ) ≤ |g| ^ (k * (d : ℤ)) := zpow_le_zpow_right₀ hg1.le hkd
    have h1 : |g| ^ d ≤ |x| := by
      rw [habs, hGd]
      calc |g| ^ (d : ℤ) = |g| ^ (d : ℤ) * 1 := (mul_one _).symm
        _ ≤ |g| ^ (k * (d : ℤ)) * |y| := mul_le_mul hle hy.1 zero_le_one (zpow_nonneg hG0.le _)
    linarith [hx.2]

/-- **Orbit separation.**  For irreducible, monic, normalised `p`, `q`, the `j`-th point of the family of `p` and the
`j'`-th point of the family of `q` coincide only for `p = q`, `j = j'`. -/
theorem orbitPrime_placeOf_inj (hg : g ≠ 0) (hg1 : 1 < |g|) {p q : ℚ[X]} (hp : Irreducible p)
    (hq : Irreducible q) (hpm : p.Monic) (hqm : q.Monic) (hpn : 1 ≤ |p.coeff 0| ∧ |p.coeff 0| < |g| ^ p.natDegree)
    (hqn : 1 ≤ |q.coeff 0| ∧ |q.coeff 0| < |g| ^ q.natDegree) {j j' : ℤ}
    (h : orbitPrime hg (placeOf hp) j = orbitPrime hg (placeOf hq) j') : p = q ∧ j = j' := by
  have hpl : placeOf hp = placeOf (ptPoly_irreducible hg hq (j' - j)) := by
    have := congrArg (fun B => orbitPrime hg B (-j)) h
    simp only [orbitPrime_orbitPrime, add_neg_cancel, orbitPrime_zero] at this
    rw [this, ← orbitPrime_placeOf hg hq, show j' + -j = j' - j by ring]
  have hass : Associated p (ptPoly g q (j' - j)) :=
    Ideal.span_singleton_eq_span_singleton.1 (congrArg HeightOneSpectrum.asIdeal hpl)
  have heq : p = ptPoly g q (j' - j) := eq_of_monic_of_associated hpm (ptPoly_monic hg hqm _) hass
  have hdeg : p.natDegree = q.natDegree := by rw [heq, ptPoly_natDegree hg]
  have hc0 : p.coeff 0 = g ^ ((j' - j) * (q.natDegree : ℤ)) * q.coeff 0 := by rw [heq, ptPoly_coeff_zero]
  have hk := eq_zero_of_normalized hg1 (hdeg ▸ hpn) hqn hc0
  refine ⟨?_, by omega⟩
  rw [heq, hk, ptPoly_zero]

end Points

/-! ## The orbit certificate -/

section Cert

variable {g : ℚ}

/-- **The orbit certificate** of an operator with polynomial coefficients `rb` (order `n`): per orbit `o : ι`, the
canonical polynomial `can o`, the window `[a o, a o + w o)` and the orders `o0 o t`, `on o t` of `r₀`, `rₙ` at the
point `π_{o, a o + t} = ptPoly g (can o) (a o + t)`; all windows unimodular.  Every field is a finite check on the
certificate's data (irreducibility by a Rabin certificate, the factorisations and the divisibility by polynomial
identities). -/
structure OrbitCertQ (g : ℚ) (n : ℕ) (rb : ℕ → ℚ[X]) {ι : Type*} [Fintype ι] (can : ι → ℚ[X]) (a : ι → ℤ)
    (w : ι → ℕ) (o0 on : ι → ℕ → ℕ) : Prop where
  irr : ∀ o, Irreducible (can o)
  monic : ∀ o, (can o).Monic
  norm : ∀ o, 1 ≤ |(can o).coeff 0| ∧ |(can o).coeff 0| < |g| ^ (can o).natDegree
  inj : Function.Injective can
  fac0 : ∃ c₀ : ℚ, c₀ ≠ 0 ∧ ∃ e₀ : ℕ,
    rb 0 = C c₀ * X ^ e₀ * ∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ o0 o t
  facn : ∃ cₙ : ℚ, cₙ ≠ 0 ∧ ∃ eₙ : ℕ,
    rb n = C cₙ * X ^ eₙ * ∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ on o t
  sum : ∀ o, ∑ t ∈ Finset.range (w o), o0 o t = ∑ t ∈ Finset.range (w o), on o t
  divs : ∀ o, ∀ i j, ptPoly g (can o) (a o) ^ (∑ t ∈ Finset.range (w o), on o t) ∣ Phi0 rb n g (w o) i j

/-- The crude pole bound at the point `t` of a window of length `w`:
`min (∑_{l<t} on l, ∑_{t ≤ l < w} o0 l)` (`mincert_check.pole_bounds`, `P_j = max(0, -max(dL[j], dR[j]))` at growth
`0`). -/
def poleB (w : ℕ) (o0 on : ℕ → ℕ) (t : ℕ) : ℕ :=
  min (∑ l ∈ Finset.range t, on l) (∑ l ∈ Finset.range (w - t), o0 (t + l))

/-- **The crude pole divisor** `D = ∏_o ∏_t π_{o, a o + t}^{poleB t}` (MINCERT's `D` at growth `0`; the factor at
`t = 0` has exponent `0`). -/
noncomputable def Dcrude (g : ℚ) {ι : Type*} [Fintype ι] (can : ι → ℚ[X]) (a : ι → ℤ) (w : ι → ℕ)
    (o0 on : ι → ℕ → ℕ) : ℚ[X] :=
  ∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ poleB (w o) (o0 o) (on o) t

variable {ι : Type*} [Fintype ι] {n : ℕ} {rb : ℕ → ℚ[X]} {can : ι → ℚ[X]} {a : ι → ℤ} {w : ι → ℕ}
  {o0 on : ι → ℕ → ℕ}

/-- The base place of an orbit. -/
noncomputable abbrev OrbitCertQ.base (hc : OrbitCertQ g n rb can a w o0 on) (o : ι) : HeightOneSpectrum ℚ[X] :=
  placeOf (hc.irr o)

lemma OrbitCertQ.X_notMem (hc : OrbitCertQ g n rb can a w o0 on) (o : ι) : X ∉ (hc.base o).asIdeal := by
  refine X_notMem_placeOf _ fun hX => ?_
  have h0 : (can o).coeff 0 = 0 := X_dvd_iff.1 hX
  have := (hc.norm o).1
  rw [h0, abs_zero] at this
  exact absurd this (by norm_num)

/-- Separation for the certificate's orbits. -/
lemma OrbitCertQ.sep (hc : OrbitCertQ g n rb can a w o0 on) (hg : g ≠ 0) (hg1 : 1 < |g|) {o o' : ι} {j j' : ℤ}
    (h : orbitPrime hg (hc.base o) j = orbitPrime hg (hc.base o') j') : o = o' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := orbitPrime_placeOf_inj hg hg1 (hc.irr o) (hc.irr o') (hc.monic o) (hc.monic o')
    (hc.norm o) (hc.norm o') h
  exact ⟨hc.inj h1, h2⟩

open Classical in
/-- The valuation of an orbit product at a place. -/
lemma OrbitCertQ.intValuation_prod (hc : OrbitCertQ g n rb can a w o0 on) (hg : g ≠ 0) (e : ι → ℕ → ℕ)
    (ρ : HeightOneSpectrum ℚ[X]) :
    ρ.intValuation (∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ e o t) =
      ∏ o, ∏ t ∈ Finset.range (w o),
        (if ρ = orbitPrime hg (hc.base o) (a o + t) then exp (-1 : ℤ) else 1) ^ e o t := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_pow, intValuation_irreducible (ptPoly_irreducible hg (hc.irr o) _), ← orbitPrime_placeOf hg (hc.irr o)]

/-- At the point `t₀` of the window of `o`, an orbit product has valuation `exp (-1) ^ e o t₀`. -/
lemma OrbitCertQ.intValuation_prod_at (hc : OrbitCertQ g n rb can a w o0 on) (hg : g ≠ 0) (hg1 : 1 < |g|)
    (e : ι → ℕ → ℕ) {o : ι} {t₀ : ℕ} (ht₀ : t₀ < w o) :
    (orbitPrime hg (hc.base o) (a o + t₀)).intValuation
        (∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ e o t) = exp (-1 : ℤ) ^ e o t₀ := by
  classical
  rw [hc.intValuation_prod hg e, Finset.prod_eq_single o, Finset.prod_eq_single t₀, if_pos rfl]
  · intro t _ ht
    rw [if_neg fun h => ht (by have := (hc.sep hg hg1 h).2; omega), one_pow]
  · intro h; exact absurd (Finset.mem_range.2 ht₀) h
  · intro o' _ ho'
    refine Finset.prod_eq_one fun t _ => ?_
    rw [if_neg fun h => ho' (hc.sep hg hg1 h).1.symm, one_pow]
  · intro h; exact absurd (Finset.mem_univ o) h

/-- Away from the windows an orbit product is a unit. -/
lemma OrbitCertQ.intValuation_prod_out (hc : OrbitCertQ g n rb can a w o0 on) (hg : g ≠ 0) (e : ι → ℕ → ℕ)
    {ρ : HeightOneSpectrum ℚ[X]} (hρ : ∀ o, ∀ t < w o, ρ ≠ orbitPrime hg (hc.base o) (a o + t)) :
    ρ.intValuation (∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ e o t) = 1 := by
  classical
  rw [hc.intValuation_prod hg e]
  refine Finset.prod_eq_one fun o _ => Finset.prod_eq_one fun t ht => ?_
  rw [if_neg (hρ o t (Finset.mem_range.1 ht)), one_pow]

/-- `C c₀ xᵉ` is a unit at every place other than `x`. -/
lemma intValuation_C_mul_X_pow_mul {ρ : HeightOneSpectrum ℚ[X]} (hρ : X ∉ ρ.asIdeal) {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (e₀ : ℕ) (Q : ℚ[X]) : ρ.intValuation (C c₀ * X ^ e₀ * Q) = ρ.intValuation Q := by
  have h1 : ρ.intValuation (C c₀) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 fun hm =>
    ρ.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm (isUnit_C.2 (isUnit_iff_ne_zero.2 hc₀)))
  have h2 : ρ.intValuation X = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 hρ
  rw [map_mul, map_mul, map_pow, h1, h2, one_pow, one_mul, one_mul]

lemma vfam_smul (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X]) (j : ℤ) (i : ℕ) (x : QRat ℚ g) :
    vfam hg B j (ofAdd i • x : QRat ℚ g) = vfam hg B (j + i) x := by
  induction i generalizing j with
  | zero => rw [Nat.cast_zero, add_zero, ofAdd_zero, one_smul]
  | succ i ih =>
    rw [← σF_smul, vfam_shift, ih, show j + 1 + (i : ℤ) = j + ((i + 1 : ℕ) : ℤ) by push_cast; ring]

end Cert

/-! ## `FinOrbitNF` from the certificate -/

section Main

variable {g : ℚ} {ι : Type*} [Fintype ι] {rb : ℕ → ℚ[X]} {can : ι → ℚ[X]} {a : ι → ℤ} {w : ι → ℕ}
  {o0 on : ι → ℕ → ℕ}

private lemma det_comp_ne_zero_aux {P Y G : Dg g} {k : ℕ} (htc : P.coeff 0 ≠ 0) (hG : ExactOrd G k)
    (hfac : P = Y * G) : (comp G k).det ≠ 0 := by
  rcases k with _ | m
  · rw [Matrix.det_isEmpty]; exact one_ne_zero
  · have hG0 : G.coeff 0 ≠ 0 := fun h => htc (by rw [hfac, coeff_mul_zero, h, mul_zero])
    rw [det_comp]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (div_ne_zero hG0 hG.2)

/-- `exp (-1) ^ a * (exp (-1) ^ b)⁻¹ ≤ 1` for `b ≤ a`. -/
private lemma exp_pow_mul_inv_le {x y : ℕ} (h : y ≤ x) :
    exp (-1 : ℤ) ^ x * (exp (-1 : ℤ) ^ y)⁻¹ ≤ 1 := by
  rw [← exp_nsmul, ← exp_nsmul, ← exp_neg, ← exp_add, ← exp_zero, exp_le_exp]
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  omega

/-- **`FinOrbitNF` at growth `0` from the orbit certificate.**  For `P` of exact order `n ≥ 1` with polynomial
coefficients `rb`, an orbit certificate, and a right factor `G` of exact order `k ≤ n`, the ratio `det C_G` has a
gauge `F` with `det C_G · σ(F) / F = z xᵉ`, and `Dcrude · pl_G / F` has no pole at a finite nonzero point.  This is
`FinOrbitNF` (S8's `Thm7`) with `Om = 1` and `D = Dcrude`. -/
theorem finOrbit_of_orbitCert (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (hg1 : 1 < |g|) {P Y G : Dg g} {n k : ℕ}
    (hP : ExactOrd P n) (hn1 : 1 ≤ n) (hPc : ∀ i ≤ n, P.coeff i = ιQ g (rb i))
    (hc : OrbitCertQ g n rb can a w o0 on) (hG : ExactOrd G k) (hkn : k ≤ n) (hfac : P = Y * G) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧
      (∃ z : ℚ, ∃ e : ℤ, (comp G k).det * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e) ∧
      ∀ I, ∃ N : ℕ, ∃ p : ℚ[X], xQ ^ N * (ιQ g (Dcrude g can a w o0 on) * pl G k n I / F) = ιQ g p := by
  classical
  have hg0 := hg.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the coefficients
  have hPoly : PolyCoeffs P := fun i => by
    by_cases hi : i ≤ m + 1
    · exact ⟨rb i, by rw [hPc i hi, ιQ_apply]⟩
    · exact ⟨0, by rw [hP.1 i (by omega), map_zero, map_zero]⟩
  obtain ⟨c₀, hc₀, e₀, hr0⟩ := hc.fac0
  obtain ⟨cₙ, hcₙ, eₙ, hrn⟩ := hc.facn
  have hrb0 : rb 0 ≠ 0 := by
    rw [hr0]
    refine mul_ne_zero (mul_ne_zero (C_ne_zero.2 hc₀) (pow_ne_zero _ X_ne_zero))
      (Finset.prod_ne_zero_iff.2 fun o _ => Finset.prod_ne_zero_iff.2 fun t _ =>
        pow_ne_zero _ (ptPoly_irreducible hg0 (hc.irr o) _).ne_zero)
  have h0 : P.coeff 0 ≠ 0 := by rw [hPc 0 (by omega)]; exact ιQ_ne_zero hrb0
  have hn : P.coeff (m + 1) ≠ 0 := hP.2
  have hcG : (comp G k).det ≠ 0 := det_comp_ne_zero_aux h0 hG hfac
  have hsol := isSol_pl hP hG hfac
  have hu : ∃ I, pl G k (m + 1) I ≠ 0 :=
    ⟨_, by rw [pl_first hG hkn]; exact one_ne_zero⟩
  -- the valuations of `p₀`, `pₙ` on the families
  have hv0 : ∀ B j, vfam hg0 B j (P.coeff 0) = (orbitPrime hg0 B j).intValuation
      (∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ o0 o t) ∨ X ∈ (orbitPrime hg0 B j).asIdeal :=
    fun B j => by
      by_cases hX : X ∈ (orbitPrime hg0 B j).asIdeal
      · exact Or.inr hX
      · left; rw [hPc 0 (by omega), vfam_ιQ, hr0, intValuation_C_mul_X_pow_mul hX hc₀]
  have hvn : ∀ B j, vfam hg0 B j (P.coeff (m + 1)) = (orbitPrime hg0 B j).intValuation
      (∏ o, ∏ t ∈ Finset.range (w o), ptPoly g (can o) (a o + t) ^ on o t) ∨ X ∈ (orbitPrime hg0 B j).asIdeal :=
    fun B j => by
      by_cases hX : X ∈ (orbitPrime hg0 B j).asIdeal
      · exact Or.inr hX
      · left; rw [hPc (m + 1) le_rfl, vfam_ιQ, hrn, intValuation_C_mul_X_pow_mul hX hcₙ]
  -- on the family of `can o`: exact orders in the window, units outside
  have hXo : ∀ o j, X ∉ (orbitPrime hg0 (hc.base o) j).asIdeal := fun o j =>
    X_notMem_orbitPrime hg0 (hc.X_notMem o) j
  have hin0 : ∀ o, ∀ t < w o, vfam hg0 (hc.base o) (a o + t) (P.coeff 0) = exp (-1 : ℤ) ^ o0 o t := by
    intro o t ht
    rcases hv0 (hc.base o) (a o + t) with h | h
    · rw [h, hc.intValuation_prod_at hg0 hg1 o0 ht]
    · exact absurd h (hXo o _)
  have hinn : ∀ o, ∀ t < w o, vfam hg0 (hc.base o) (a o + t) (P.coeff (m + 1)) = exp (-1 : ℤ) ^ on o t := by
    intro o t ht
    rcases hvn (hc.base o) (a o + t) with h | h
    · rw [h, hc.intValuation_prod_at hg0 hg1 on ht]
    · exact absurd h (hXo o _)
  -- a place off every window is a unit place for `p₀` and `pₙ`
  have hoff : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal →
      (∀ o, ∀ t < w o, ρ ≠ orbitPrime hg0 (hc.base o) (a o + t)) →
      ρ.intValuation (rb 0) = 1 ∧ ρ.intValuation (rb (m + 1)) = 1 := fun ρ hρ hno =>
    ⟨by rw [hr0, intValuation_C_mul_X_pow_mul hρ hc₀, hc.intValuation_prod_out hg0 o0 hno],
      by rw [hrn, intValuation_C_mul_X_pow_mul hρ hcₙ, hc.intValuation_prod_out hg0 on hno]⟩
  have hunit : ∀ B j, X ∉ (orbitPrime hg0 B j).asIdeal →
      (∀ o, ∀ t < w o, orbitPrime hg0 B j ≠ orbitPrime hg0 (hc.base o) (a o + t)) →
      vfam hg0 B j (P.coeff 0) = 1 ∧ vfam hg0 B j (P.coeff (m + 1)) = 1 := fun B j hX hno => by
    rw [hPc 0 (by omega), hPc (m + 1) le_rfl, vfam_ιQ, vfam_ιQ]
    exact hoff _ hX hno
  -- the pole divisor at an interior point
  have hDval : ∀ o, ∀ t < w o, vfam hg0 (hc.base o) (a o + t) (ιQ g (Dcrude g can a w o0 on)) =
      exp (-1 : ℤ) ^ poleB (w o) (o0 o) (on o) t := fun o t ht => by
    rw [vfam_ιQ, Dcrude, hc.intValuation_prod_at hg0 hg1 (fun o => poleB (w o) (o0 o) (on o)) ht]
  refine finOrbit_core hg hPoly h0 hn hcG hsol hu (Dcrude g can a w o0 on) fun ρ hρ => ?_
  by_cases hA : ∃ o : ι, ∃ i : ℤ, ρ = orbitPrime hg0 (hc.base o) i
  · -- `ρ` lies on the family of the orbit `o`
    obtain ⟨o, i, rfl⟩ := hA
    refine ⟨hc.base o, i, a o, w o, hc.X_notMem o, rfl, fun j hj => ?_, ?_, fun t hit ht0 htw => ?_⟩
    · refine hunit _ _ (hXo o j) fun o' t' ht' h => ?_
      obtain ⟨rfl, rfl⟩ := hc.sep hg0 hg1 h
      omega
    · -- window unimodularity from the polynomial check
      refine unimod_of_poly_cert hg0 (hc.base o) rb hPc hn (a o) (w o) (ptPoly g (can o) (a o))
        (∑ t ∈ Finset.range (w o), on o t) (hc.divs o) ?_ ?_
      · rw [Delta, map_prod, vfam_ιQ, intValuation_irreducible (ptPoly_irreducible hg0 (hc.irr o) _),
          if_pos (orbitPrime_placeOf hg0 (hc.irr o) _), ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [vfam_smul, hinn o t (Finset.mem_range.1 ht)]
      · rw [Finset.prod_congr rfl fun t ht => hin0 o t (Finset.mem_range.1 ht),
          Finset.prod_congr rfl fun t ht => hinn o t (Finset.mem_range.1 ht),
          Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hc.sum o]
    · -- the crude pole bound at the interior point `a o + t`
      subst hit
      rw [hDval o t htw]
      have hL : ∏ l ∈ Finset.range t, (vfam hg0 (hc.base o) (a o + l) (P.coeff (m + 1)))⁻¹ =
          (exp (-1 : ℤ) ^ ∑ l ∈ Finset.range t, on o l)⁻¹ := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun l hl => by rw [hinn o l (by have := Finset.mem_range.1 hl; omega)]
      have hR : ∏ l ∈ Finset.range (w o - t), (vfam hg0 (hc.base o) (a o + w o - 1 - l) (P.coeff 0))⁻¹ =
          (exp (-1 : ℤ) ^ ∑ l ∈ Finset.range (w o - t), o0 o (t + l))⁻¹ := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
          ← Finset.prod_range_reflect (fun l => (exp (-1 : ℤ) ^ o0 o (t + l))⁻¹)]
        refine Finset.prod_congr rfl fun l hl => ?_
        have hl' := Finset.mem_range.1 hl
        rw [show a o + (w o : ℤ) - 1 - (l : ℤ) = a o + ((t + (w o - t - 1 - l) : ℕ) : ℤ) by push_cast; omega,
          hin0 o _ (by omega)]
      rw [hL, hR]
      by_cases hmin : ∑ l ∈ Finset.range t, on o l ≤ ∑ l ∈ Finset.range (w o - t), o0 o (t + l)
      · left
        exact exp_pow_mul_inv_le (by rw [poleB, min_eq_left hmin])
      · right
        exact exp_pow_mul_inv_le (by rw [poleB, min_eq_right (by omega)])
  · -- `ρ` lies on no certified family: `p₀`, `pₙ` are units on its whole family
    push Not at hA
    refine ⟨ρ, 0, 0, 0, hρ, (orbitPrime_zero hg0 ρ).symm, fun j _ => ?_,
      unimod_dmat_regular (vfam_shift hg0 ρ) (fun j i => by
        obtain ⟨p, hp⟩ := hPoly i; rw [hp]; exact vfam_poly_le_one hg0 ρ j p) 0 0
        (fun i hi => absurd hi (Nat.not_lt_zero _)),
      fun t _ _ ht => absurd ht (Nat.not_lt_zero _)⟩
    refine hunit _ _ (X_notMem_orbitPrime hg0 hρ j) fun o t _ h => hA o (a o + t - j) ?_
    have := congrArg (fun B => orbitPrime hg0 B (-j)) h
    simp only [orbitPrime_orbitPrime, add_neg_cancel, orbitPrime_zero] at this
    rw [this, sub_eq_add_neg]

end Main

end JonesRec.Ore.Sys
