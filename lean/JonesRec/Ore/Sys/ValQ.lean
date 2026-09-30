import JonesRec.Ore.Sys.Trop
import JonesRec.Ore.Sys.OrbitVal
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import JonesRec.Ore.DCurvGlue

/-!
# The system route: the concrete valuations of `ℚ(x)`, `σ(x) = g x` (S6 and S7′ instantiated)

* `intValuation_comap`: an adic valuation transported along a ring automorphism of a Dedekind domain.
* `valuation_qShift_eq`: a statement about valuations of `p(g x)` for polynomials extends to all of `ℚ(x)`.
* `v0 g` (the `x`-adic valuation) and `vInf g` (the valuation at `∞`, `exp (deg)`) on `QRat ℚ g`, both `σ`-invariant
  (`v0_sigma`, `vInf_sigma`), so S6 applies: `ord0_pl` (`ord₀ (pl J) ≥ -μ`) and `deg_pl` (`deg (pl J) ≤ δ`).
* `orbitPrime g P₀ j = {p : p(gʲ x) ∈ P₀}` and `vfam g P₀ j`: the valuations at the points `β gʲ` of the q-orbit
  of the roots `β` of the prime `P₀` (the certificate's index `j`: `comp_mem_orbitPrime`; every finite place is index
  `0` of its own family, `vfam_zero`); `vfam_shift` (`vfam j ∘ σ = vfam (j + 1)`), `vfam_poly_le_one`, `vfam_X`,
  `vfam_const`, and `vfam_far` (a nonzero rational function is a unit at all but finitely many points of the orbit,
  when `P₀ ≠ (x)` and `g` is not a root of unity; via `orbitPrime_injective`): the hypotheses of `Sys/OrbitVal.lean`.
* Ready to use: `pole_bounds_vfam` (the crude pole bounds), `growth_vfam`, `growth_zero_vfam` (growth `0` of any
  ratio, e.g. `c_G`, over a range containing its support), `unimod_of_poly_cert` (the certificate's integrality check
  of `Φ₀ = ∏ C₀(gⁱ x)` mod `π^s`, via `DCurvGlue.smul_dmat_eq_Phi0`), `ord0_X_zpow_mul_le_one` (`xᵘ · pl J` is
  integral at `0`), `vInf_le_exp_iff` (`deg ≤ δ`).

**Headlines** (namespace `JonesRec.Ore.Sys`): `onQ`, `v0`, `vInf`, `intValuation_comap`, **`v0_sigma`**,
**`vInf_sigma`**, **`ord0_pl`**, **`deg_pl`**, `ord0_X_zpow_mul_le_one`, `vInf_le_exp_iff`, `orbitPrime`, **`vfam`**,
`vfam_shift`, `vfam_poly_le_one`, `vfam_X`, `vfam_const`, `comp_mem_orbitPrime`, `orbitPrime_zero`, `vfam_zero`,
**`orbitPrime_injective`**, `vfam_far`, `PolyCoeffs`, `orbitData_vfam`, `hfin_vfam`, **`pole_bounds_vfam`**,
`growth_vfam`, **`growth_zero_vfam`**, **`unimod_of_poly_cert`**.

Landed from the L7 pilot S6 (`Inst.lean`, renamed `ValQ`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative

/-! ## Adic valuations along ring automorphisms -/

section Transport

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- `v_P (τ r) = v_{τ⁻¹ P} (r)`. -/
theorem intValuation_comap (τ : R ≃+* R) (P w : HeightOneSpectrum R)
    (hw : w.asIdeal = P.asIdeal.comap τ) (r : R) : P.intValuation (τ r) = w.intValuation r := by
  by_cases hr : r = 0
  · simp [hr]
  have hτr : τ r ≠ 0 := by simpa using hr
  have key : ∀ n : ℕ, P.intValuation (τ r) ≤ exp (-(n : ℤ)) ↔ w.intValuation r ≤ exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem, hw,
      ← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm, Ideal.mem_comap]
  obtain ⟨m₁, h₁⟩ : ∃ m : ℕ, P.intValuation (τ r) = exp (-(m : ℤ)) := ⟨_, P.intValuation_if_neg hτr⟩
  obtain ⟨m₂, h₂⟩ : ∃ m : ℕ, w.intValuation r = exp (-(m : ℤ)) := ⟨_, w.intValuation_if_neg hr⟩
  have a₁ := (key m₁).1 h₁.le
  have a₂ := (key m₂).2 h₂.le
  rw [h₂, exp_le_exp] at a₁
  rw [h₁, exp_le_exp] at a₂
  rw [h₁, h₂, exp_inj]
  omega

end Transport

/-! ## Valuations of `c(g x)` -/

section QShift

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- If `V (p(g x)) = W (p)` for all polynomials, then `V (c(g x)) = W (c)` for all rational functions. -/
theorem valuation_qShift_eq (V W : Valuation (RatFunc ℚ) Γ₀) {g : ℚ} (hg : g ≠ 0)
    (h : ∀ p : ℚ[X], V (algebraMap ℚ[X] (RatFunc ℚ) (p.comp (Polynomial.C g * Polynomial.X))) =
      W (algebraMap ℚ[X] (RatFunc ℚ) p)) (c : RatFunc ℚ) : V (qShift ℚ g c) = W c := by
  rw [← RatFunc.num_div_denom c, map_div₀, qShift_algebraMap hg, qShift_algebraMap hg, map_div₀, map_div₀, h, h]

/-- `σ` on `QRat ℚ g` is `qShift` on `RatFunc ℚ`. -/
lemma ofRat_symm_sigma (g : ℚ) (a : QRat ℚ g) :
    (QRat.ofRat g).symm (σF a) = qShift ℚ g ((QRat.ofRat g).symm a) := by
  have h := QRat.smul_one_ofRat (q := g) ((QRat.ofRat g).symm a)
  rw [RingEquiv.apply_symm_apply] at h
  show (QRat.ofRat g).symm (ofAdd 1 • a) = _
  rw [h, RingEquiv.symm_apply_apply]

/-- A valuation on `RatFunc ℚ`, seen on `QRat ℚ g`. -/
noncomputable def onQ (g : ℚ) (V : Valuation (RatFunc ℚ) Γ₀) : Valuation (QRat ℚ g) Γ₀ :=
  V.comap (QRat.ofRat g).symm.toRingHom

lemma onQ_apply (g : ℚ) (V : Valuation (RatFunc ℚ) Γ₀) (a : QRat ℚ g) :
    onQ g V a = V ((QRat.ofRat g).symm a) := rfl

lemma onQ_sigma (g : ℚ) (hg : g ≠ 0) (V W : Valuation (RatFunc ℚ) Γ₀)
    (h : ∀ p : ℚ[X], V (algebraMap ℚ[X] (RatFunc ℚ) (p.comp (Polynomial.C g * Polynomial.X))) =
      W (algebraMap ℚ[X] (RatFunc ℚ) p)) (a : QRat ℚ g) : onQ g V (σF a) = onQ g W a := by
  rw [onQ_apply, onQ_apply, ofRat_symm_sigma, valuation_qShift_eq V W hg h]

end QShift

/-! ## The `x`-adic valuation and the valuation at `∞`: S6 for `ℚ(x)` -/

section ZeroInfty

variable {g : ℚ}

lemma coeff_zero_comp (g : ℚ) (p : ℚ[X]) : (p.comp (Polynomial.C g * Polynomial.X)).coeff 0 = p.coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

lemma idealX_comap (hg : g ≠ 0) :
    (Polynomial.idealX ℚ).asIdeal = (Polynomial.idealX ℚ).asIdeal.comap (polyShift ℚ g hg) := by
  ext p
  rw [Ideal.mem_comap, Polynomial.idealX_span, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    Polynomial.X_dvd_iff, Polynomial.X_dvd_iff]
  show _ ↔ (polyShift ℚ g hg p).coeff 0 = 0
  rw [polyShift_apply, coeff_zero_comp]

/-- The `x`-adic valuation on `QRat ℚ g` (`v0 x = exp (-1)`). -/
noncomputable def v0 (g : ℚ) : Valuation (QRat ℚ g) ℤᵐ⁰ :=
  onQ g ((Polynomial.idealX ℚ).valuation (RatFunc ℚ))

/-- **`σ` preserves the `x`-adic valuation.** -/
theorem v0_sigma (hg : g ≠ 0) (a : QRat ℚ g) : v0 g (σF a) = v0 g a :=
  onQ_sigma g hg _ _ (fun p => by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      ← polyShift_apply ℚ g hg, intValuation_comap (polyShift ℚ g hg) _ _ (idealX_comap hg)]) a

open Classical in
/-- The valuation at `∞` on `QRat ℚ g`: `vInf c = exp (deg c)`. -/
noncomputable def vInf (g : ℚ) : Valuation (QRat ℚ g) ℤᵐ⁰ := onQ g (RatFunc.inftyValuation ℚ)

open Classical in
/-- **`σ` preserves the valuation at `∞`.** -/
theorem vInf_sigma (hg : g ≠ 0) (a : QRat ℚ g) : vInf g (σF a) = vInf g a :=
  onQ_sigma g hg _ _ (fun p => by
    by_cases hp : p = 0
    · subst hp; rw [Polynomial.zero_comp]
    have hp' : p.comp (Polynomial.C g * Polynomial.X) ≠ 0 := by
      intro h
      apply hp
      have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X g hg, mul_one, Polynomial.natDegree_zero] at this
      rw [Polynomial.eq_C_of_natDegree_eq_zero this] at h ⊢
      simpa using h
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hp',
      RatFunc.inftyValuation.polynomial _ hp, Polynomial.natDegree_comp,
      Polynomial.natDegree_C_mul_X g hg, mul_one]) a

variable {k n : ℕ} {G : Dg g}

/-- **S6 at `0`**: `v0 (pl J) ≤ exp μ`, i.e. `ord₀ (pl J) ≥ -μ`, from the hull hypothesis at `0` and a dual
certificate for the table `tRow N k` (the certificate's `mu_tropical`). -/
theorem ord0_pl (hg : g ≠ 0) (hG : ExactOrd G (k + 1)) (N : ℕ → ℤ)
    (hN : ∀ l : Fin (k + 1), v0 g (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ))
    (u : Fin n → ℤ) (w : Fin (k + 1) → ℤ) (hd : DualOK (tRow N k) n u w) (μ : ℤ)
    (hμ : -μ ≤ ∑ i, u i + ∑ l, w l) (J : Incr (k + 1) n) : v0 g (pl G (k + 1) n J) ≤ exp μ :=
  val_pl_le_exp_tRow (v0 g) (v0_sigma hg) hG n N hN u w hd μ hμ J

/-- **S6 at `∞`**: `vInf (pl J) ≤ exp δ`, i.e. `deg (pl J) ≤ δ` (the certificate's `delta`). -/
theorem deg_pl (hg : g ≠ 0) (hG : ExactOrd G (k + 1)) (N : ℕ → ℤ)
    (hN : ∀ l : Fin (k + 1), vInf g (G.coeff l / G.coeff (k + 1)) ≤ tw ((N l - N (k + 1) : ℤ) : WithTop ℤ))
    (u : Fin n → ℤ) (w : Fin (k + 1) → ℤ) (hd : DualOK (tRow N k) n u w) (δ : ℤ)
    (hδ : -δ ≤ ∑ i, u i + ∑ l, w l) (J : Incr (k + 1) n) : vInf g (pl G (k + 1) n J) ≤ exp δ :=
  val_pl_le_exp_tRow (vInf g) (vInf_sigma hg) hG n N hN u w hd δ hδ J

open Classical in
/-- `vInf c ≤ exp δ` is `intDegree c ≤ δ` for `c ≠ 0`. -/
lemma vInf_le_exp_iff {c : QRat ℚ g} (hc : c ≠ 0) (δ : ℤ) :
    vInf g c ≤ exp δ ↔ RatFunc.intDegree ((QRat.ofRat g).symm c) ≤ δ := by
  rw [vInf, onQ_apply, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero _ (by simpa using hc),
    exp_le_exp]

end ZeroInfty

/-! ## The valuations along one q-orbit: S7′ for `ℚ(x)` -/

section OrbitFamily

variable {g : ℚ}

lemma comp_comp_CX (p : ℚ[X]) (a b : ℚ) :
    (p.comp (Polynomial.C a * Polynomial.X)).comp (Polynomial.C b * Polynomial.X) =
      p.comp (Polynomial.C (a * b) * Polynomial.X) := by
  rw [Polynomial.comp_assoc]
  congr 1
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [← mul_assoc, ← Polynomial.C_mul]

/-- The primes of one q-orbit: `orbitPrime P₀ j = {p : p(gʲ x) ∈ P₀}`, the prime at the points `β gʲ`, `β` the roots of
`P₀` (unit C's and the certificate's index `j`: `point_poly(can, j)` has the roots `β gʲ`). -/
noncomputable def orbitPrime (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (j : ℤ) : HeightOneSpectrum ℚ[X] where
  asIdeal := P₀.asIdeal.comap (polyShift ℚ (g ^ j) (zpow_ne_zero j hg))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    apply P₀.ne_bot
    have := Ideal.map_comap_of_surjective _ (polyShift ℚ (g ^ j) (zpow_ne_zero j hg)).surjective P₀.asIdeal
    rw [h, Ideal.map_bot] at this
    exact this.symm

lemma orbitPrime_succ (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (j : ℤ) :
    (orbitPrime hg P₀ (j + 1)).asIdeal =
      (orbitPrime hg P₀ j).asIdeal.comap (polyShift ℚ g hg) := by
  ext p
  simp only [orbitPrime, Ideal.mem_comap, polyShift_apply]
  rw [comp_comp_CX, zpow_add_one₀ hg, mul_comm (g ^ j) g]

/-- The valuation at the `j`-th point of the orbit, on `QRat ℚ g`. -/
noncomputable def vfam (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (j : ℤ) : Valuation (QRat ℚ g) ℤᵐ⁰ :=
  onQ g ((orbitPrime hg P₀ j).valuation (RatFunc ℚ))

/-- **The shift**: `vfam j ∘ σ = vfam (j + 1)`. -/
theorem vfam_shift (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (j : ℤ) (a : QRat ℚ g) :
    vfam hg P₀ j (σF a) = vfam hg P₀ (j + 1) a :=
  onQ_sigma g hg _ _ (fun p => by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      ← polyShift_apply ℚ g hg, intValuation_comap (polyShift ℚ g hg) _ _ (orbitPrime_succ hg P₀ j)]) a

/-- Polynomials are integral at every point of the orbit. -/
theorem vfam_poly_le_one (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (j : ℤ) (p : ℚ[X]) :
    vfam hg P₀ j (QRat.ofRat g (algebraMap ℚ[X] (RatFunc ℚ) p)) ≤ 1 := by
  rw [vfam, onQ_apply, RingEquiv.symm_apply_apply]
  exact HeightOneSpectrum.valuation_le_one _ p

/-- The orbit family starts at `P₀`: `orbitPrime P₀ 0 = P₀`. -/
lemma orbitPrime_zero (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) : orbitPrime hg P₀ 0 = P₀ := by
  ext p
  simp only [orbitPrime, Ideal.mem_comap, polyShift_apply, zpow_zero, Polynomial.C_1, one_mul,
    Polynomial.comp_X]

/-- `vfam P₀ 0` is the valuation at `P₀` itself: every finite place `≠ x` is index `0` of its own orbit family. -/
lemma vfam_zero (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (a : QRat ℚ g) :
    vfam hg P₀ 0 a = P₀.valuation (RatFunc ℚ) ((QRat.ofRat g).symm a) := by
  rw [vfam, onQ_apply, orbitPrime_zero]

/-- The certificate's `point_poly(can, j)` (up to a constant): `p(g⁻ʲ x)` lies in `orbitPrime j` when `p ∈ P₀`. -/
lemma comp_mem_orbitPrime (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) {p : ℚ[X]} (hp : p ∈ P₀.asIdeal) (j : ℤ) :
    p.comp (Polynomial.C (g ^ j)⁻¹ * Polynomial.X) ∈ (orbitPrime hg P₀ j).asIdeal := by
  simp only [orbitPrime, Ideal.mem_comap, polyShift_apply]
  rw [comp_comp_CX, inv_mul_cancel₀ (zpow_ne_zero j hg), Polynomial.C_1, one_mul, Polynomial.comp_X]
  exact hp

/-- `x` is a unit at every point of an orbit other than that of `0`. -/
lemma vfam_X (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (hX : Polynomial.X ∉ P₀.asIdeal) (j : ℤ) :
    vfam hg P₀ j (QRat.ofRat g RatFunc.X) = 1 := by
  rw [vfam, onQ_apply, RingEquiv.symm_apply_apply, ← RatFunc.algebraMap_X,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
  intro hmem
  apply hX
  have hmem' : Polynomial.X ∈ (orbitPrime hg P₀ j).asIdeal := hmem
  simp only [orbitPrime] at hmem'
  rw [Ideal.mem_comap, polyShift_apply, Polynomial.X_comp] at hmem'
  have : Polynomial.X = Polynomial.C (g ^ j)⁻¹ * (Polynomial.C (g ^ j) * Polynomial.X) := by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (zpow_ne_zero j hg), Polynomial.C_1, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hmem'

/-- Nonzero constants are units at every point. -/
lemma vfam_const (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (j : ℤ) {κ : ℚ} (hκ : κ ≠ 0) :
    vfam hg P₀ j (QRat.ofRat g (RatFunc.C κ)) = 1 := by
  rw [vfam, onQ_apply, RingEquiv.symm_apply_apply, ← RatFunc.algebraMap_C,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
  intro hmem
  exact (orbitPrime hg P₀ j).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hmem (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hκ)))

/-- `g` is not a root of unity, for integer exponents. -/
lemma zpow_ne_one_of (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {t : ℤ} (ht : t ≠ 0) : g ^ t ≠ 1 := by
  rcases Int.eq_nat_or_neg t with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact g_pow_ne_one hg (by omega)
  · rw [zpow_neg, zpow_natCast, inv_ne_one]; exact g_pow_ne_one hg (by omega)

/-- If `ρ ∣ ρ(h x)`, `ρ(0) ≠ 0` and `h ≠ 0`, then `h ^ deg ρ = 1`. -/
lemma pow_natDegree_eq_one_of_dvd_comp {ρ : ℚ[X]} (hρ0 : ρ ≠ 0) (hρc : ρ.coeff 0 ≠ 0) {h : ℚ} (hh : h ≠ 0)
    (hdvd : ρ ∣ ρ.comp (Polynomial.C h * Polynomial.X)) : h ^ ρ.natDegree = 1 := by
  obtain ⟨r, hr⟩ := hdvd
  have hc0 : (ρ.comp (Polynomial.C h * Polynomial.X)).coeff 0 = ρ.coeff 0 := coeff_zero_comp h ρ
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, Polynomial.coeff_zero] at hc0
    exact hρc hc0.symm
  have hdeg : r.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X h hh, mul_one,
      Polynomial.natDegree_mul hρ0 hr0] at this
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hr
  have hc : r.coeff 0 = 1 := by
    have := hc0
    rw [hr, Polynomial.coeff_mul_C] at this
    have h' : ρ.coeff 0 * r.coeff 0 = ρ.coeff 0 * 1 := by rw [mul_one]; exact this
    exact mul_left_cancel₀ hρc h'
  have hl := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul_X h hh]; exact one_ne_zero),
    hc, Polynomial.C_1, mul_one, Polynomial.leadingCoeff_C_mul_X] at hl
  have hlc : ρ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hρ0
  exact mul_left_cancel₀ hlc (hl.trans (mul_one _).symm)

/-- **The points of an orbit are distinct**: `j ↦ orbitPrime j` is injective when the orbit is not that of `0` and
`g` is not a root of unity. -/
theorem orbitPrime_injective (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (P₀ : HeightOneSpectrum ℚ[X])
    (hX : Polynomial.X ∉ P₀.asIdeal) : Function.Injective (orbitPrime hg.1 P₀) := by
  intro j j' hjj
  set ρ := Submodule.IsPrincipal.generator P₀.asIdeal
  have hspan : P₀.asIdeal = Ideal.span {ρ} := (Ideal.span_singleton_generator P₀.asIdeal).symm
  have hρ0 : ρ ≠ 0 := fun h => P₀.ne_bot (by rw [hspan, h, Ideal.span_singleton_eq_bot.2 rfl])
  have hprime : Prime ρ := (Ideal.span_singleton_prime hρ0).1 (hspan ▸ P₀.isPrime)
  have hρc : ρ.coeff 0 ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 h
    rcases hprime.irreducible.isUnit_or_isUnit hq with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · apply hX
      rw [hspan, Ideal.mem_span_singleton]
      obtain ⟨u, hu⟩ := hu
      exact ⟨↑u⁻¹, by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
  have hd : 1 ≤ ρ.natDegree := by
    by_contra h0
    have h0' : ρ.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0'] at hprime
    have hc : ρ.coeff 0 ≠ 0 := hρc
    exact hprime.not_unit (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hc))
  have hgj : ∀ i : ℤ, g ^ i ≠ 0 := fun i => zpow_ne_zero i hg.1
  -- `q = ρ(g^{-j} x)` lies in `orbitPrime j`, hence in `orbitPrime j'`
  have hq : ρ.comp (Polynomial.C (g ^ j)⁻¹ * Polynomial.X) ∈ (orbitPrime hg.1 P₀ j).asIdeal := by
    simp only [orbitPrime, Ideal.mem_comap, polyShift_apply]
    rw [comp_comp_CX, inv_mul_cancel₀ (hgj j), Polynomial.C_1, one_mul, Polynomial.comp_X, hspan]
    exact Ideal.mem_span_singleton_self ρ
  rw [hjj] at hq
  simp only [orbitPrime, Ideal.mem_comap, polyShift_apply] at hq
  rw [comp_comp_CX, hspan, Ideal.mem_span_singleton] at hq
  have hh : (g ^ j)⁻¹ * g ^ j' = g ^ (j' - j) := by rw [zpow_sub₀ hg.1, div_eq_inv_mul]
  rw [hh] at hq
  have hpow := pow_natDegree_eq_one_of_dvd_comp hρ0 hρc (hgj _) hq
  rw [← zpow_natCast, ← zpow_mul] at hpow
  by_contra hne
  exact zpow_ne_one_of hg (mul_ne_zero (sub_ne_zero.2 (Ne.symm hne)) (by exact_mod_cast (by omega : ρ.natDegree ≠ 0)))
    hpow

/-- **Finitely many poles and zeros on the orbit**: a nonzero rational function is a unit at all points of the
orbit with `|j| ≥ M`. -/
theorem vfam_far (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (P₀ : HeightOneSpectrum ℚ[X]) (hX : Polynomial.X ∉ P₀.asIdeal)
    (a : QRat ℚ g) (ha : a ≠ 0) : ∃ M : ℕ, ∀ j : ℤ, (M : ℤ) ≤ |j| → vfam hg.1 P₀ j a = 1 := by
  classical
  set c := (QRat.ofRat g).symm a
  have hn : c.num ≠ 0 := RatFunc.num_ne_zero (by simpa [c] using ha)
  have hd : c.denom ≠ 0 := RatFunc.denom_ne_zero c
  set S : Set (HeightOneSpectrum ℚ[X]) :=
    {Q | Q.asIdeal ∣ Ideal.span {c.num}} ∪ {Q | Q.asIdeal ∣ Ideal.span {c.denom}}
  have hS : S.Finite := (Ideal.finite_factors (by simpa using hn)).union
    (Ideal.finite_factors (by simpa using hd))
  have hT : {j : ℤ | vfam hg.1 P₀ j a ≠ 1}.Finite := by
    refine (hS.preimage (orbitPrime_injective hg P₀ hX).injOn).subset fun j hj => ?_
    simp only [Set.mem_setOf_eq] at hj
    simp only [Set.mem_preimage, S, Set.mem_union, Set.mem_setOf_eq, Ideal.dvd_span_singleton]
    by_contra hno
    push Not at hno
    apply hj
    rw [vfam, onQ_apply, show (QRat.ofRat g).symm a = c from rfl, ← RatFunc.num_div_denom c, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      (HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl _ _).2 hno.1,
      (HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl _ _).2 hno.2, div_one]
  obtain ⟨A, hA⟩ := hT.bddAbove
  obtain ⟨B, hB⟩ := hT.bddBelow
  refine ⟨(max |A| |B|).toNat + 1, fun j hj => ?_⟩
  by_contra hne
  have h1 := hA hne
  have h2 := hB hne
  have : |j| ≤ max |A| |B| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le B; have := le_max_right |A| |B|; linarith
    · have := le_abs_self A; have := le_max_left |A| |B|; linarith
  have h3 : ((max |A| |B|).toNat : ℤ) = max |A| |B| := Int.toNat_of_nonneg (le_trans (abs_nonneg A) (le_max_left _ _))
  push_cast at hj
  omega

end OrbitFamily

/-! ## The orbit lemmas for `ℚ(x)`, ready to use -/

section Concrete

variable {g : ℚ} {m s : ℕ} {P : Dg g} {c : QRat ℚ g} {u : Incr s (m + 1) → QRat ℚ g}

/-- The coefficients of `P` are polynomials. -/
def PolyCoeffs (P : Dg g) : Prop := ∀ i, ∃ p : ℚ[X], P.coeff i = QRat.ofRat g (algebraMap ℚ[X] (RatFunc ℚ) p)

/-- `OrbitData` for the concrete orbit family. -/
theorem orbitData_vfam (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) (hc : c ≠ 0) (a b : ℤ)
    (hout : ∀ j, (j < a ∨ b < j) → vfam hg P₀ j (P.coeff 0) = 1 ∧ vfam hg P₀ j (P.coeff (m + 1)) = 1 ∧
      vfam hg P₀ j c = 1) : OrbitData (vfam hg P₀) P m a b c where
  shift := vfam_shift hg P₀
  int j i := by obtain ⟨p, hp⟩ := hP i; rw [hp]; exact vfam_poly_le_one hg P₀ j p
  p0 := h0
  pn := hn
  c0 := hc
  out := hout

/-- The far-away hypothesis of the orbit lemmas, for any vector over `ℚ(x)`. -/
theorem hfin_vfam (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (P₀ : HeightOneSpectrum ℚ[X]) (hX : Polynomial.X ∉ P₀.asIdeal)
    {ι : Type*} [Fintype ι] (u : ι → QRat ℚ g) :
    ∃ M : ℕ, ∀ I, u I ≠ 0 → ∀ j : ℤ, (M : ℤ) ≤ |j| → vfam hg.1 P₀ j (u I) = 1 := by
  classical
  choose! Mf hMf using fun I (hI : u I ≠ 0) => vfam_far hg P₀ hX (u I) hI
  refine ⟨Finset.univ.sup Mf, fun I hI j hj => hMf I hI j (le_trans ?_ hj)⟩
  exact_mod_cast Finset.le_sup (f := Mf) (Finset.mem_univ I)

/-- **S7′ for `ℚ(x)`, the pole bounds**: on the orbit of `P₀` (not the orbit of `0`), a nonzero solution of the
system with ratio `c` satisfies, for every `t`,
`(∏_{i<t} v_{a+i}(c)) ‖u‖_{a+t} ≤ ∏_{i<t} v_{a+i}(pₙ)⁻¹` and `‖u‖_{b+1-t} ≤ ∏_{i<t} v_{b-i}(c) v_{b-i}(p₀)⁻¹`. -/
theorem pole_bounds_vfam (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (P₀ : HeightOneSpectrum ℚ[X])
    (hX : Polynomial.X ∉ P₀.asIdeal) (hP : PolyCoeffs P) (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0)
    (hc : c ≠ 0) (a b : ℤ)
    (hout : ∀ j, (j < a ∨ b < j) → vfam hg.1 P₀ j (P.coeff 0) = 1 ∧ vfam hg.1 P₀ j (P.coeff (m + 1)) = 1 ∧
      vfam hg.1 P₀ j c = 1)
    (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) (t : ℕ) :
    (∏ i ∈ Finset.range t, vfam hg.1 P₀ (a + i) c) * nv (vfam hg.1 P₀ (a + t)) u ≤
        ∏ i ∈ Finset.range t, (vfam hg.1 P₀ (a + i) (P.coeff (m + 1)))⁻¹ ∧
      nv (vfam hg.1 P₀ (b + 1 - t)) u ≤
        ∏ i ∈ Finset.range t, (vfam hg.1 P₀ (b - i) c * (vfam hg.1 P₀ (b - i) (P.coeff 0))⁻¹) := by
  have hd := orbitData_vfam hg.1 P₀ hP h0 hn hc a b hout
  obtain ⟨M, hM⟩ := hfin_vfam hg P₀ hX u
  exact ⟨pole_left hd hsol (nv_eq_one_left hd hsol hu hM) t,
    pole_right hd hsol (nv_eq_one_right hd hsol hu hM) t⟩

/-- **S7′ for `ℚ(x)`, growth `0`**: if the transfer over `[a, a + w) ⊇ [a, b]` is unimodular at the orbit point
`a`, the ratio has growth `0` on the orbit: `∏_{i<w} v_{a+i}(c) = 1`. -/
theorem growth_vfam (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (P₀ : HeightOneSpectrum ℚ[X])
    (hX : Polynomial.X ∉ P₀.asIdeal) (hP : PolyCoeffs P) (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0)
    (hc : c ≠ 0) (a b : ℤ)
    (hout : ∀ j, (j < a ∨ b < j) → vfam hg.1 P₀ j (P.coeff 0) = 1 ∧ vfam hg.1 P₀ j (P.coeff (m + 1)) = 1 ∧
      vfam hg.1 P₀ j c = 1)
    (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) (w : ℕ) (hw : b + 1 ≤ a + w)
    (hU : Unimod (vfam hg.1 P₀ a) (dmat P (m + 1) w)) : ∏ i ∈ Finset.range w, vfam hg.1 P₀ (a + i) c = 1 := by
  have hd := orbitData_vfam hg.1 P₀ hP h0 hn hc a b hout
  obtain ⟨M, hM⟩ := hfin_vfam hg P₀ hX u
  exact growth_eq_one hd hsol hu hM w hw hU

/-- **Window unimodularity from the polynomial certificate.**  With `Φ₀ = ∏ C₀(gⁱ x)` the polynomial transfer
(`DCurvGlue.lean`: `Δ_w • Φ_w = Φ₀.map ι`, `Δ_w = ∏_{i<w} σⁱ(pₙ)`), if every entry of `Φ₀` is divisible by `π^s`,
the valuation of `Δ_w` at the orbit point `a` is that of `π^s` (e.g. `π` the certificate's `point_poly(can, a)`,
`s = ∑_{i<w} ord_π pₙ(gⁱ x)`, at any prime factor of `π`), and the orders of `p₀`, `pₙ` balance over the window,
then the transfer is unimodular at `a` (the certificate's `unimodular` flag). -/
theorem unimod_of_poly_cert (hg : g ≠ 0) (P₀ : HeightOneSpectrum ℚ[X]) (rb : ℕ → ℚ[X])
    (hPc : ∀ i ≤ m + 1, P.coeff i = ιQ g (rb i)) (hn : P.coeff (m + 1) ≠ 0) (a : ℤ) (w : ℕ) (π : ℚ[X]) (e : ℕ)
    (hdiv : ∀ i j, π ^ e ∣ Phi0 rb (m + 1) g w i j)
    (hΔ : vfam hg P₀ a (Delta P (m + 1) w) = vfam hg P₀ a (ιQ g π) ^ e)
    (hsum : ∏ i ∈ Finset.range w, vfam hg P₀ (a + i) (P.coeff 0) =
      ∏ i ∈ Finset.range w, vfam hg P₀ (a + i) (P.coeff (m + 1))) :
    Unimod (vfam hg P₀ a) (dmat P (m + 1) w) := by
  have hΔ0 : Delta P (m + 1) w ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => smul_ne_zero' i hn
  refine unimod_of_cert (vfam_shift hg P₀) hn a w _ hΔ0 (fun i j => ?_) hsum
  have h := congrFun (congrFun (smul_dmat_eq_Phi0 hg rb P hPc hn w) i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h
  rw [h, hΔ]
  obtain ⟨q, hq⟩ := hdiv i j
  rw [hq, map_mul, map_pow, Valuation.map_mul, map_pow]
  calc vfam hg P₀ a (ιQ g π) ^ e * vfam hg P₀ a (ιQ g q) ≤ vfam hg P₀ a (ιQ g π) ^ e * 1 :=
        mul_le_mul_right (by rw [ιQ_apply]; exact vfam_poly_le_one hg P₀ a q) _
    _ = vfam hg P₀ a (ιQ g π) ^ e := mul_one _

/-- **Growth `0` of any ratio on the orbit** (for `c = c_G = det (comp G s)`, the input of the gauge normal form of
Theorem 7): if `P`'s window `[a, b]` has a unimodular transfer, every nonzero solution's ratio `c` has, over some
range `[a', a' + w')` that contains `[a, b]` and outside of which `c` is a unit on the orbit, `∏ v_i(c) = 1`. -/
theorem growth_zero_vfam (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (P₀ : HeightOneSpectrum ℚ[X])
    (hX : Polynomial.X ∉ P₀.asIdeal) (hP : PolyCoeffs P) (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0)
    (hc : c ≠ 0) (a b : ℤ)
    (hout : ∀ j, (j < a ∨ b < j) → vfam hg.1 P₀ j (P.coeff 0) = 1 ∧ vfam hg.1 P₀ j (P.coeff (m + 1)) = 1)
    (w : ℕ) (hw : a + w = b + 1) (hU : Unimod (vfam hg.1 P₀ a) (dmat P (m + 1) w))
    (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) :
    ∃ (a' : ℤ) (w' : ℕ), a' ≤ a ∧ b + 1 ≤ a' + w' ∧
      (∀ j, (j < a' ∨ a' + w' ≤ j) → vfam hg.1 P₀ j c = 1) ∧
      ∏ i ∈ Finset.range w', vfam hg.1 P₀ (a' + i) c = 1 := by
  obtain ⟨Mc, hMc⟩ := vfam_far hg P₀ hX c hc
  obtain ⟨M, hM⟩ := hfin_vfam hg P₀ hX u
  set a' := min a (-(Mc : ℤ))
  set w' := (max (b + 1) ((Mc : ℤ) + 1) - a').toNat
  have hw' : (w' : ℤ) = max (b + 1) ((Mc : ℤ) + 1) - a' :=
    Int.toNat_of_nonneg (by have := min_le_left a (-(Mc : ℤ)); have := le_max_left (b + 1) ((Mc : ℤ) + 1); omega)
  have hca : ∀ j, (j < a' ∨ a' + w' ≤ j) → vfam hg.1 P₀ j c = 1 := fun j hj => by
    refine hMc j ?_
    rcases hj with hj | hj
    · have := min_le_right a (-(Mc : ℤ)); rw [abs_of_neg (by omega)]; omega
    · have := le_max_right (b + 1) ((Mc : ℤ) + 1); rw [abs_of_nonneg (by omega)]; omega
  refine ⟨a', w', min_le_left _ _, by have := le_max_left (b + 1) ((Mc : ℤ) + 1); omega, hca, ?_⟩
  have hint : ∀ j i, vfam hg.1 P₀ j (P.coeff i) ≤ 1 := fun j i => by
    obtain ⟨p, hp⟩ := hP i; rw [hp]; exact vfam_poly_le_one hg.1 P₀ j p
  exact growth_eq_one_range (vfam_shift hg.1 P₀) hint h0 hn hc hout w hw hU a' w' (min_le_left _ _)
    (by have := le_max_left (b + 1) ((Mc : ℤ) + 1); omega) hca hsol hu hM

/-- `v0 (xᵘ) = exp (-μ)`. -/
lemma v0_X_zpow (μ : ℤ) : v0 g (QRat.ofRat g RatFunc.X ^ μ) = exp (-μ) := by
  rw [v0, onQ_apply, map_zpow₀, RingEquiv.symm_apply_apply, map_zpow₀, Polynomial.valuation_X_eq_neg_one, ← exp_zsmul,
    smul_eq_mul, mul_neg, mul_one]

/-- **S6 at `0`, integral form**: `xᵘ · pl J` has no pole at `0`. -/
theorem ord0_X_zpow_mul_le_one {a : QRat ℚ g} {μ : ℤ} (h : v0 g a ≤ exp μ) :
    v0 g (QRat.ofRat g RatFunc.X ^ μ * a) ≤ 1 := by
  rw [Valuation.map_mul, v0_X_zpow]
  calc exp (-μ) * v0 g a ≤ exp (-μ) * exp μ := mul_le_mul_right h _
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

end Concrete

end JonesRec.Ore.Sys
