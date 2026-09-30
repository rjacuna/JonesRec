import JonesRec.Ore.Sys.Edge
import JonesRec.Ore.GaussP

/-!
# The system route: the expansions of `K(x)` at `x = 0` and at `x = ∞` (S4, instances)

* `resc c`: `f(x) ↦ f(c x)` on Laurent series (coefficient `i` times `cⁱ`), a ring hom for `c ≠ 0`.
* `invX`: `x ↦ 1/x` on `K(x)`.
* Polynomials: `exp0_co_poly`, `expInf_co_poly`; order and leading coefficient at `0` are the trailing degree and
  coefficient, at `∞` minus the degree and the leading coefficient.

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `lau_qShift`: the Laurent expansion at `0` intertwines the q-shift of `K(x)` with `resc q`;
  `invX_qShift`: `invX ∘ σ_q = σ_{q⁻¹} ∘ invX`.
* **`exp0 q hq : Expansion (QRat K q) K`** with `λ = q` (the expansion at `x = 0`) and **`expInf q hq`** with
  `λ = q⁻¹` (the expansion at `x = ∞` in `t = 1/x`; coefficient `i` is the coefficient of `x^(-i)`).
* `dg0 g`, `dgInf g` for `Dg g`, and their values on integer polynomials `dg0_co_ιZx`, `dgInf_co_ιZx`.

Landed from the L7 pilot S4 (`EdgeInst.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open Multiplicative JonesRec.Ore
open scoped LaurentSeries RatFunc

variable {K : Type*} [Field K]

/-! ## Rescaling Laurent series -/

/-- `f(x) ↦ f(c x)`: the `i`-th coefficient times `cⁱ`. -/
noncomputable def rescFun (c : K) (f : LaurentSeries K) : LaurentSeries K where
  coeff i := c ^ i * f.coeff i
  isPWO_support' := f.isPWO_support.mono fun i hi => by
    simp only [Function.mem_support] at hi ⊢; exact right_ne_zero_of_mul hi

@[simp] lemma rescFun_coeff (c : K) (f : LaurentSeries K) (i : ℤ) :
    (rescFun c f).coeff i = c ^ i * f.coeff i := rfl

/-- `f(x) ↦ f(c x)` as a ring hom (`c ≠ 0`). -/
noncomputable def resc (c : K) (hc : c ≠ 0) : LaurentSeries K →+* LaurentSeries K where
  toFun := rescFun c
  map_one' := by
    ext i
    rw [rescFun_coeff, HahnSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' f g := by
    ext a
    have hsub : Finset.antidiagonal (rescFun c f).isPWO_support (rescFun c g).isPWO_support a ⊆
        Finset.antidiagonal f.isPWO_support g.isPWO_support a := fun ij hij => by
      rw [Finset.mem_antidiagonal] at hij ⊢
      refine ⟨?_, ?_, hij.2.2⟩
      · have := hij.1; simp only [HahnSeries.mem_support, rescFun_coeff] at this ⊢
        exact right_ne_zero_of_mul this
      · have := hij.2.1; simp only [HahnSeries.mem_support, rescFun_coeff] at this ⊢
        exact right_ne_zero_of_mul this
    have hzero : ∀ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support a,
        ij ∉ Finset.antidiagonal (rescFun c f).isPWO_support (rescFun c g).isPWO_support a →
          (rescFun c f).coeff ij.1 * (rescFun c g).coeff ij.2 = 0 := fun ij hij hnot => by
      rw [Finset.mem_antidiagonal] at hij hnot
      simp only [HahnSeries.mem_support, rescFun_coeff, not_and, ne_eq] at hij hnot
      by_cases h1 : f.coeff ij.1 = 0
      · simp [h1]
      · by_cases h2 : g.coeff ij.2 = 0
        · simp [h2]
        · exact absurd hij.2.2 (hnot (mul_ne_zero (zpow_ne_zero _ hc) h1) (mul_ne_zero (zpow_ne_zero _ hc) h2))
    rw [rescFun_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum,
      Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [rescFun_coeff, rescFun_coeff, ← hij.2.2, zpow_add₀ hc]; ring
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]

@[simp] lemma resc_coeff (c : K) (hc : c ≠ 0) (f : LaurentSeries K) (i : ℤ) :
    (resc c hc f).coeff i = c ^ i * f.coeff i := rfl

/-! ## The expansion at `0` -/

/-- The Laurent expansion at `x = 0`. -/
noncomputable abbrev lau : RatFunc K →+* LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)

/-- A polynomial's Laurent expansion. -/
theorem lau_coeff_poly (p : Polynomial K) (i : ℤ) :
    (lau (algebraMap (Polynomial K) (RatFunc K) p)).coeff i = if i < 0 then 0 else p.coeff i.natAbs := by
  have h := RatFunc.coe_coe (F := K) p
  rw [RatFunc.coePolynomial] at h
  rw [lau, ← h, PowerSeries.coeff_coe, Polynomial.coeff_coe]

/-- **The q-shift in Laurent series**: `lau (c(qx)) = resc q (lau c)`. -/
theorem lau_qShift {q : K} (hq : q ≠ 0) (c : RatFunc K) : lau (qShift K q c) = resc q hq (lau c) := by
  have key : (lau.comp (qShift K q)).comp (algebraMap (Polynomial K) (RatFunc K)) =
      ((resc q hq).comp lau).comp (algebraMap (Polynomial K) (RatFunc K)) := by
    refine RingHom.ext fun p => ?_
    ext i
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [qShift_algebraMap hq, lau_coeff_poly, resc_coeff, lau_coeff_poly, Polynomial.comp_C_mul_X_coeff]
    split_ifs with h
    · simp
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
      simp [mul_comm]
  exact congrArg (fun φ : RatFunc K →+* LaurentSeries K => φ c)
    (IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) key)

/-- Products of Laurent series with terms bounded below multiply at the bottom. -/
theorem lau_mul_low (a b : LaurentSeries K) (m n : ℤ) (ha : ∀ i < m, a.coeff i = 0)
    (hb : ∀ i < n, b.coeff i = 0) : (∀ i < m + n, (a * b).coeff i = 0) ∧ (a * b).coeff (m + n) = a.coeff m * b.coeff n := by
  have hsa : ∀ i ∈ a.support, m ≤ i := fun i hi => by
    by_contra h; exact (HahnSeries.mem_support _ _).1 hi (ha i (not_le.1 h))
  have hsb : ∀ i ∈ b.support, n ≤ i := fun i hi => by
    by_contra h; exact (HahnSeries.mem_support _ _).1 hi (hb i (not_le.1 h))
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    have := hsa _ hij.1; have := hsb _ hij.2.1; omega
  · rw [HahnSeries.coeff_mul]
    by_cases hmem : (m, n) ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support (m + n)
    · rw [Finset.sum_eq_single_of_mem (m, n) hmem]
      intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      have := hsa _ hij.1; have := hsb _ hij.2.1
      exact absurd (Prod.ext (by omega) (by omega)) hne
    · rw [Finset.sum_eq_zero fun ij hij => ?_]
      · rw [Finset.mem_antidiagonal] at hmem
        by_cases h1 : a.coeff m = 0
        · rw [h1, zero_mul]
        · by_cases h2 : b.coeff n = 0
          · rw [h2, mul_zero]
          · exact absurd ⟨(HahnSeries.mem_support _ _).2 h1, (HahnSeries.mem_support _ _).2 h2, rfl⟩ hmem
      · rw [Finset.mem_antidiagonal] at hij
        have := hsa _ hij.1; have := hsb _ hij.2.1
        have e1 : ij.1 = m := by omega
        have e2 : ij.2 = n := by omega
        exact absurd (by rw [Finset.mem_antidiagonal]; exact ⟨e1 ▸ hij.1, e2 ▸ hij.2.1, rfl⟩) hmem

/-- The coefficient functional of a ring hom into Laurent series. -/
noncomputable def coOf {F : Type*} [Field F] (φ : F →+* LaurentSeries K) : F →+ (ℤ → K) where
  toFun a i := (φ a).coeff i
  map_zero' := by funext i; simp
  map_add' a b := by funext i; simp

/-- An expansion from an injective ring hom into Laurent series that intertwines `σ` with `resc λ`. -/
noncomputable def expOf {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]
    (φ : F →+* LaurentSeries K) (lam : K) (hlam : lam ≠ 0)
    (hφ : ∀ a, φ (ofAdd (1 : ℕ) • a) = resc lam hlam (φ a)) : Expansion F K where
  co := coOf φ
  lam := lam
  lam_ne := hlam
  co_one := by
    funext i; simp only [coOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, HahnSeries.coeff_one]
    by_cases h : i = 0
    · subst h; simp
    · rw [if_neg h, Pi.single_eq_of_ne h]
  mul_low a b m n ha hb := by
    simp only [coOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul] at ha hb ⊢
    exact (lau_mul_low _ _ m n ha hb).1
  mul_at a b m n ha hb := by
    simp only [coOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul] at ha hb ⊢
    exact (lau_mul_low _ _ m n ha hb).2
  twist a i := by
    simp only [coOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hφ, resc_coeff]
  exists_ord a ha := by
    simp only [coOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hne : φ a ≠ 0 := (map_ne_zero_iff φ φ.injective).2 ha
    refine ⟨(φ a).order, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi, ?_⟩
    exact fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)

lemma expOf_co {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]
    (φ : F →+* LaurentSeries K) (lam : K) (hlam : lam ≠ 0)
    (hφ : ∀ a, φ (ofAdd (1 : ℕ) • a) = resc lam hlam (φ a)) (a : F) (i : ℤ) :
    (expOf φ lam hlam hφ).co a i = (φ a).coeff i := rfl

/-- **The expansion at `x = 0`** of `QRat K q`, `λ = q`. -/
noncomputable def exp0 (q : K) (hq : q ≠ 0) : Expansion (QRat K q) K :=
  expOf (lau.comp (QRat.ofRat q).symm.toRingHom) q hq fun a => by
    show lau (qShift K q a) = _
    exact lau_qShift hq a

theorem exp0_co (q : K) (hq : q ≠ 0) (c : RatFunc K) (i : ℤ) :
    (exp0 q hq).co (QRat.ofRat q c) i = (lau c).coeff i := rfl

/-! ## `x ↦ 1/x`, and the expansion at `x = ∞` -/

lemma eval₂_inv_X_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    p.eval₂ (algebraMap K (RatFunc K)) (RatFunc.X)⁻¹ ≠ 0 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  letI : Invertible ((RatFunc.X : RatFunc K)⁻¹) := invertibleOfNonzero (inv_ne_zero hX)
  intro h
  have h2 := Polynomial.eval₂_reverse_mul_pow (algebraMap K (RatFunc K)) ((RatFunc.X : RatFunc K)⁻¹) p
  rw [h, invOf_eq_inv, inv_inv] at h2
  have h3 : p.reverse.eval₂ (algebraMap K (RatFunc K)) RatFunc.X = 0 := by
    rcases mul_eq_zero.1 h2 with h4 | h4
    · exact h4
    · exact absurd (pow_eq_zero_iff'.1 h4).1 (inv_ne_zero hX)
  have h5 : p.reverse.eval₂ (algebraMap K (RatFunc K)) RatFunc.X =
      algebraMap (Polynomial K) (RatFunc K) p.reverse := by
    have h6 := Polynomial.eval₂_algebraMap_X p.reverse (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K))
    rwa [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, RatFunc.algebraMap_X] at h6
  rw [h5] at h3
  exact (Polynomial.reverse_eq_zero.1 ((map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).1 h3)) ▸ hp <| rfl

/-- `x ↦ 1/x` on `K(x)`. -/
noncomputable def invX : RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom (algebraMap K (RatFunc K)) (RatFunc.X)⁻¹) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact eval₂_inv_X_ne_zero (nonZeroDivisors.ne_zero hp)

lemma invX_algebraMap (p : Polynomial K) :
    invX (algebraMap (Polynomial K) (RatFunc K) p) = p.eval₂ (algebraMap K (RatFunc K)) (RatFunc.X)⁻¹ := by
  simp [invX]

/-- `invX ∘ σ_q = σ_{q⁻¹} ∘ invX`. -/
theorem invX_qShift {q : K} (hq : q ≠ 0) (c : RatFunc K) :
    invX (qShift K q c) = qShift K q⁻¹ (invX c) := by
  have key : (invX.comp (qShift K q)).comp (algebraMap (Polynomial K) (RatFunc K)) =
      ((qShift K q⁻¹).comp invX).comp (algebraMap (Polynomial K) (RatFunc K)) := by
    ext p
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [qShift_algebraMap hq, invX_algebraMap, invX_algebraMap]
      simp only [Polynomial.C_comp, Polynomial.eval₂_C]
      rw [RatFunc.algebraMap_eq_C, qShift_C]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [qShift_algebraMap hq, invX_algebraMap, invX_algebraMap]
      simp only [Polynomial.X_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [map_inv₀, qShift_X (inv_ne_zero hq), mul_inv, ← map_inv₀, inv_inv]
      rfl
  exact congrArg (fun φ : RatFunc K →+* RatFunc K => φ c)
    (IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K)) key)

/-- **The expansion at `x = ∞`** of `QRat K q`, in `t = 1/x`, `λ = q⁻¹`: coefficient `i` is that of `x^(-i)`. -/
noncomputable def expInf (q : K) (hq : q ≠ 0) : Expansion (QRat K q) K :=
  expOf ((lau.comp invX).comp (QRat.ofRat q).symm.toRingHom) q⁻¹ (inv_ne_zero hq) fun a => by
    show lau (invX (qShift K q a)) = _
    rw [invX_qShift hq]
    exact lau_qShift (inv_ne_zero hq) _

theorem expInf_co (q : K) (hq : q ≠ 0) (c : RatFunc K) (i : ℤ) :
    (expInf q hq).co (QRat.ofRat q c) i = (lau (invX c)).coeff i := rfl

/-! ## Polynomials -/

theorem exp0_co_poly (q : K) (hq : q ≠ 0) (p : Polynomial K) (i : ℤ) :
    (exp0 q hq).co (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) i =
      if i < 0 then 0 else p.coeff i.natAbs := by
  rw [exp0_co, lau_coeff_poly]

lemma lau_inv_X_pow (j : ℕ) : lau ((RatFunc.X : RatFunc K)⁻¹ ^ j) = HahnSeries.single (-(j : ℤ)) 1 := by
  rw [map_pow, map_inv₀, RatFunc.coe_X, HahnSeries.inv_single, inv_one, HahnSeries.single_pow]
  simp

theorem expInf_co_poly (q : K) (hq : q ≠ 0) (p : Polynomial K) (i : ℤ) :
    (expInf q hq).co (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) i =
      if 0 < i then 0 else p.coeff i.natAbs := by
  rw [expInf_co, invX_algebraMap, Polynomial.eval₂_eq_sum_range, map_sum, HahnSeries.coeff_sum]
  simp only [map_mul, RatFunc.algebraMap_eq_C, lau_inv_X_pow]
  have hC : ∀ a : K, lau (RatFunc.C a) = HahnSeries.C a := fun a => by
    ext i
    rw [← RatFunc.algebraMap_C, lau_coeff_poly, HahnSeries.C_apply, HahnSeries.coeff_single, Polynomial.coeff_C]
    by_cases h : i = 0
    · subst h; simp
    · rw [if_neg h]; split_ifs <;> first | rfl | omega
  simp only [hC, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (by omega), mul_zero]
  · rw [Finset.sum_eq_single i.natAbs]
    · rw [if_pos (by omega), mul_one]
    · intro j _ hj; rw [if_neg (by omega), mul_zero]
    · intro hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-! ## Order and leading coefficient of polynomials and rational functions -/

namespace Expansion

variable (q : K) (hq : q ≠ 0)

/-- At `0`: the order of a polynomial is its trailing degree, the leading coefficient its trailing coefficient. -/
theorem exp0_ord_poly {p : Polynomial K} (hp : p ≠ 0) :
    (exp0 q hq).ord (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) = p.natTrailingDegree ∧
    (exp0 q hq).lead (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) = p.trailingCoeff := by
  have hlow : (exp0 q hq).Low (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) p.natTrailingDegree :=
    fun i hi => by
      rw [exp0_co_poly]; split_ifs with h
      · rfl
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  have hco : (exp0 q hq).co (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) p.natTrailingDegree =
      p.trailingCoeff := by
    rw [exp0_co_poly, if_neg (by omega), Int.natAbs_natCast]; rfl
  have hne : p.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  exact ⟨ord_eq hlow (hco ▸ hne), by rw [lead_eq hlow (hco ▸ hne), hco]⟩

/-- At `∞`: the order of a polynomial is minus its degree, the leading coefficient the usual one. -/
theorem expInf_ord_poly {p : Polynomial K} (hp : p ≠ 0) :
    (expInf q hq).ord (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) = -(p.natDegree : ℤ) ∧
    (expInf q hq).lead (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) = p.leadingCoeff := by
  have hlow : (expInf q hq).Low (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) (-(p.natDegree : ℤ)) :=
    fun i hi => by
      rw [expInf_co_poly]; split_ifs with h
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hco : (expInf q hq).co (QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) p)) (-(p.natDegree : ℤ)) =
      p.leadingCoeff := by
    rw [expInf_co_poly, if_neg (by omega), Int.natAbs_neg, Int.natAbs_natCast]; rfl
  have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  exact ⟨ord_eq hlow (hco ▸ hne), by rw [lead_eq hlow (hco ▸ hne), hco]⟩

/-- At `∞` the order of a rational function is minus its `intDegree` (`deg num - deg denom`). -/
theorem expInf_ord_eq_neg_intDegree {c : RatFunc K} (hc : c ≠ 0) :
    (expInf q hq).ord (QRat.ofRat q c) = -c.intDegree := by
  have hn : c.num ≠ 0 := RatFunc.num_ne_zero hc
  have hd : c.denom ≠ 0 := RatFunc.denom_ne_zero c
  have e : QRat.ofRat q c = QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) c.num) /
      QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) c.denom) := by
    rw [← map_div₀, RatFunc.num_div_denom]
  have hn' : QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) c.num) ≠ 0 :=
    (map_ne_zero_iff _ (QRat.ofRat q).injective).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hn)
  have hd' : QRat.ofRat q (algebraMap (Polynomial K) (RatFunc K) c.denom) ≠ 0 :=
    (map_ne_zero_iff _ (QRat.ofRat q).injective).2 ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).2 hd)
  rw [e, ord_div _ hn' hd', (expInf_ord_poly q hq hn).1, (expInf_ord_poly q hq hd).1, RatFunc.intDegree]
  ring

end Expansion

/-! ## The operator ring `Dg g = ℚ(x)[E; x ↦ g x]` and integer coefficient lists -/

section Dg

variable (g : ℤ) (hg : (g : ℚ) ≠ 0)

/-- The expansion at `0` of `ℚ(x)` for `Dg g` (`λ = g`). -/
noncomputable abbrev dg0 : Expansion (QRat ℚ (g : ℚ)) ℚ := exp0 (g : ℚ) hg
/-- The expansion at `∞` of `ℚ(x)` for `Dg g` (`λ = g⁻¹`; certificate slope `γ` is slope `-γ` here). -/
noncomputable abbrev dgInf : Expansion (QRat ℚ (g : ℚ)) ℚ := expInf (g : ℚ) hg

lemma ιZx_eq_ofRat (a : Polynomial ℤ) :
    ιZx g a = QRat.ofRat (g : ℚ) (algebraMap (Polynomial ℚ) (RatFunc ℚ) (a.map (Int.castRingHom ℚ))) := rfl

/-- The coefficients of an integer polynomial at `0`: `co (a) i = a_i` (`0` for `i < 0`). -/
theorem dg0_co_ιZx (a : Polynomial ℤ) (i : ℤ) :
    (dg0 g hg).co (ιZx g a) i = if i < 0 then 0 else (a.coeff i.natAbs : ℚ) := by
  rw [ιZx_eq_ofRat, exp0_co_poly, Polynomial.coeff_map, eq_intCast]

/-- The coefficients of an integer polynomial at `∞`: `co (a) i = a_{-i}` (`0` for `i > 0`). -/
theorem dgInf_co_ιZx (a : Polynomial ℤ) (i : ℤ) :
    (dgInf g hg).co (ιZx g a) i = if 0 < i then 0 else (a.coeff i.natAbs : ℚ) := by
  rw [ιZx_eq_ofRat, expInf_co_poly, Polynomial.coeff_map, eq_intCast]

end Dg

end JonesRec.Ore.Sys
