import Mathlib
import JonesRec.Recon.LaurentInterp
import JonesRec.Engine.Algorithm

/-!
# Coefficients from values on a rotated grid of roots of unity

The first step of the linear coefficient bound: a bound on the values of an integral Laurent polynomial on a grid of
points of the unit circle bounds each of its coefficients.  Let `P` have its exponents in the band `[lo, lo + K)`
(`InBand P lo K`), let `ω` be a primitive `K`-th root of unity and `θ ≠ 0`.  On the rotated grid `θ ω^k`,
`0 ≤ k < K`, the characters `k ↦ ω^{kt}` of `ℤ/K` for `0 ≤ t < K` are orthogonal, which gives the discrete Fourier
inversion formula
`K · P_{lo+s} = Σ_{k<K} P(θ ω^k) · (θ ω^k)^{-(lo+s)}`   (`coeff_dft`).
When `|θ| = 1` every factor `(θ ω^k)^{-(lo+s)}` has absolute value `1`, so `|P(θ ω^k)| ≤ B` for all `k` gives
`|P_e| ≤ B` for every exponent `e` (`abs_coeff_le_of_grid`; outside the band `P_e = 0`).  This is the discrete
Cauchy estimate; the band only has to be long enough to contain the support of `P`.

The rotation `θ = exp(i)` keeps the grid away from the roots of unity, where the engine divides by zero.  No
nonzero power of `exp(i) ω^k` is `1` (`grid_pow_ne_one`), since that would make `π` rational.  Hence every quantum
integer `[j] = (A^{2j} - A^{-2j}) / (A^2 - A^{-2})`, `j ≥ 1`, of the engine is nonzero at `A = exp(i) ω^k`
(`grid_qint_ne_zero`), and in particular the grid meets the engine's genericity condition
`∀ j, 1 ≤ j → j ≤ L → Engine.qint A j ≠ 0` for every bound `L` (`grid_generic`), e.g. `L = 3n + 1`.  So the engine's
value at a grid point may be used in place of the Jones polynomial's once they are known to agree at generic points.

Mathlib supplies primitive roots of unity (`IsPrimitiveRoot`, with `zpow_eq_one_iff_dvd` and `norm'_eq_one`), the
geometric-sum identity `mul_neg_geom_sum`, `Complex.exp_eq_one_iff` and the irrationality of `π`
(`irrational_pi`).  `LaurentInterp.lean` supplies the band and the finite-sum form of a band polynomial
(`eq_sum_of_inBand`).

**Headlines.** `coeff_dft`, `abs_coeff_le_of_grid`, `abs_coeff_le_of_expGrid` (the case `θ = exp(i)`),
`grid_pow_ne_one`, `grid_qint_ne_zero`, `grid_generic`.
-/

namespace JonesRec.Recon

open LaurentPolynomial Complex

/-- The `k`-th grid point `θ ω^k`, as a unit of `ℂ`. -/
noncomputable def gridPt {θ ω : ℂ} (hθ : θ ≠ 0) (hω : ω ≠ 0) (k : ℕ) : ℂˣ :=
  Units.mk0 (θ * ω ^ k) (mul_ne_zero hθ (pow_ne_zero _ hω))

@[simp] theorem gridPt_val {θ ω : ℂ} (hθ : θ ≠ 0) (hω : ω ≠ 0) (k : ℕ) :
    (gridPt hθ hω k : ℂ) = θ * ω ^ k := rfl

/-- Evaluation of a band polynomial at a unit, as a finite sum over the band. -/
theorem eval₂_eq_sum_of_inBand {P : ℤ[T;T⁻¹]} {lo : ℤ} {K : ℕ} (hP : InBand P lo K) (x : ℂˣ) :
    eval₂ (Int.castRingHom ℂ) x P =
      ∑ t ∈ Finset.range K, (P.coeff (lo + t) : ℂ) * (x : ℂ) ^ (lo + t) := by
  conv_lhs => rw [eq_sum_of_inBand hP]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval₂_C_mul_T, Units.val_zpow_eq_zpow_val]
  simp

/-- Orthogonality of the characters of `ℤ/K` on the band: for `t, s < K`,
`Σ_{k<K} (ω^{t-s})^k` is `K` if `t = s` and `0` otherwise. -/
theorem sum_pow_zpow_eq_ite {ω : ℂ} {K : ℕ} (hω : IsPrimitiveRoot ω K) (t s : ℕ) (ht : t < K) (hs : s < K) :
    ∑ k ∈ Finset.range K, (ω ^ ((t : ℤ) - s)) ^ k = if t = s then (K : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · set x := ω ^ ((t : ℤ) - s)
    have hx1 : x ≠ 1 := by
      intro hx
      rw [hω.zpow_eq_one_iff_dvd] at hx
      obtain ⟨c, hc⟩ := hx
      have : c = 0 := by
        rcases lt_trichotomy c 0 with h' | h' | h'
        · nlinarith
        · exact h'
        · nlinarith
      subst this; omega
    have hxK : x ^ K = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    have := mul_neg_geom_sum x K
    rw [hxK, sub_self] at this
    have h2 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    exact (mul_eq_zero.mp this).resolve_left h2

/-- **Discrete Fourier inversion.**  For `P` in the band `[lo, lo + K)`, `ω` a primitive `K`-th root of unity and
`s < K`: `K · P_{lo+s} = Σ_{k<K} P(θ ω^k) · (θ ω^k)^{-(lo+s)}`. -/
theorem coeff_dft {P : ℤ[T;T⁻¹]} {lo : ℤ} {K : ℕ} (hP : InBand P lo K) {θ ω : ℂ} (hθ : θ ≠ 0)
    (hω : IsPrimitiveRoot ω K) (s : ℕ) (hs : s < K) :
    (K : ℂ) * (P.coeff (lo + s) : ℂ) =
      ∑ k ∈ Finset.range K, eval₂ (Int.castRingHom ℂ) (gridPt hθ (hω.ne_zero (by omega)) k) P *
        (θ * ω ^ k) ^ (-(lo + s)) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  simp_rw [eval₂_eq_sum_of_inBand hP, gridPt, Units.val_mk0, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ t ∈ Finset.range K, ∑ k ∈ Finset.range K,
      (P.coeff (lo + t) : ℂ) * (θ * ω ^ k) ^ (lo + t) * (θ * ω ^ k) ^ (-(lo + s)) =
      (P.coeff (lo + t) : ℂ) * θ ^ ((t : ℤ) - s) * (if t = s then (K : ℂ) else 0) := by
    intro t ht
    rw [← sum_pow_zpow_eq_ite hω t s (Finset.mem_range.mp ht) hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz : θ * ω ^ k ≠ 0 := mul_ne_zero hθ (pow_ne_zero _ hω0)
    rw [mul_assoc, ← zpow_add₀ hz, show lo + (t : ℤ) + -(lo + s) = (t : ℤ) - s by ring, mul_zpow,
      ← zpow_natCast ω k, ← zpow_mul, mul_comm (k : ℤ), zpow_mul, zpow_natCast, mul_assoc]
  rw [Finset.sum_congr rfl key, Finset.sum_eq_single s]
  · simp [mul_comm]
  · intro t _ hts; simp [hts]
  · intro h; exact absurd (Finset.mem_range.mpr hs) h

/-- **Discrete Cauchy bound.**  If `|θ| = 1` and `|P(θ ω^k)| ≤ B` for every `k < K`, then every coefficient of the
band polynomial `P` (band `[lo, lo + K)`, `ω` a primitive `K`-th root of unity) is at most `B` in absolute value. -/
theorem abs_coeff_le_of_grid {P : ℤ[T;T⁻¹]} {lo : ℤ} {K : ℕ} (hK : 0 < K) (hP : InBand P lo K) {θ ω : ℂ}
    (hθ : ‖θ‖ = 1) (hω : IsPrimitiveRoot ω K) (B : ℝ)
    (hB : ∀ k < K, ‖eval₂ (Int.castRingHom ℂ) (gridPt (norm_ne_zero_iff.mp (by rw [hθ]; norm_num))
      (hω.ne_zero (by omega)) k) P‖ ≤ B) (e : ℤ) :
    |(P.coeff e : ℝ)| ≤ B := by
  have hθ0 : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 hK)
  by_cases he : lo ≤ e ∧ e < lo + K
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, e = lo + s := ⟨(e - lo).toNat, by omega⟩
    have hs : s < K := by omega
    have h := congrArg (‖·‖) (coeff_dft hP hθ0 hω s hs)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast] at h
    have hnorm : ∀ k : ℕ, ‖(θ * ω ^ k) ^ (-(lo + (s : ℤ)))‖ = 1 := fun k => by
      rw [norm_zpow, norm_mul, norm_pow, hθ, hω.norm'_eq_one (by omega)]; simp
    have hsum : ‖∑ k ∈ Finset.range K, eval₂ (Int.castRingHom ℂ) (gridPt hθ0 (hω.ne_zero (by omega)) k) P *
        (θ * ω ^ k) ^ (-(lo + (s : ℤ)))‖ ≤ K * B := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ k ∈ Finset.range K, B := Finset.sum_le_sum fun k hk => by
              rw [norm_mul, hnorm, mul_one]; exact hB k (Finset.mem_range.mp hk)
        _ = K * B := by simp
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have : (K : ℝ) * |(P.coeff (lo + s) : ℝ)| ≤ K * B := by linarith
    exact le_of_mul_le_mul_left this hKpos
  · have h0 : P.coeff e = 0 := by by_contra hne; exact he (hP e hne)
    rw [h0]; simpa using hB0

/-- `exp(i)` has absolute value `1`. -/
theorem norm_exp_I : ‖exp I‖ = 1 := by
  simpa using Complex.norm_exp_ofReal_mul_I 1

/-- The discrete Cauchy bound on the grid `exp(i) ω^k`, with the values stated at the points themselves. -/
theorem abs_coeff_le_of_expGrid {P : ℤ[T;T⁻¹]} {lo : ℤ} {K : ℕ} (hK : 0 < K) (hP : InBand P lo K) {ω : ℂ}
    (hω : IsPrimitiveRoot ω K) (B : ℝ)
    (hB : ∀ k < K, ∀ u : ℂˣ, (u : ℂ) = exp I * ω ^ k → ‖eval₂ (Int.castRingHom ℂ) u P‖ ≤ B) (e : ℤ) :
    |(P.coeff e : ℝ)| ≤ B :=
  abs_coeff_le_of_grid hK hP norm_exp_I hω B (fun k hk => hB k hk _ (gridPt_val _ _ k)) e

/-! ### Genericity of the grid `exp(i) · ω^k` -/

/-- No nonzero power of `exp(i) ω^k` is `1`: otherwise `exp(i m K) = 1`, so `m K ∈ 2π ℤ` and `π` is rational. -/
theorem grid_pow_ne_one {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (k m : ℕ) (hm : m ≠ 0) :
    (exp I * ω ^ k) ^ m ≠ 1 := by
  intro h
  have h2 : (exp I) ^ (m * K) = 1 := by
    calc (exp I) ^ (m * K) = (exp I) ^ (m * K) * ((ω ^ K) ^ (k * m)) := by
            rw [hω.pow_eq_one, one_pow, mul_one]
      _ = ((exp I * ω ^ k) ^ m) ^ K := by ring
      _ = 1 := by rw [h, one_pow]
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  have him := congrArg Complex.im hn
  simp at him
  have hmK : (0 : ℝ) < (m : ℝ) * K := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by intro h0; rw [h0] at him; linarith
  apply irrational_pi
  refine ⟨((m * K : ℕ) : ℚ) / (2 * n), ?_⟩
  push_cast
  field_simp
  linarith

/-- Every quantum integer `[j]`, `j ≥ 1`, of the engine is nonzero at the grid point `exp(i) ω^k`. -/
theorem grid_qint_ne_zero {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (k j : ℕ) (hj : 1 ≤ j) :
    JonesRec.Engine.qint (exp I * ω ^ k) j ≠ 0 := by
  set z := exp I * ω ^ k
  have hz : z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (hω.ne_zero (by omega)))
  have hne : ∀ a : ℕ, a ≠ 0 → z ^ (a : ℤ) - z ^ (-(a : ℤ)) ≠ 0 := by
    intro a ha h
    have h1 : z ^ (a : ℤ) = z ^ (-(a : ℤ)) := sub_eq_zero.mp h
    have h3 : z ^ (a : ℤ) * z ^ (a : ℤ) = 1 := by
      calc z ^ (a : ℤ) * z ^ (a : ℤ) = z ^ (-(a : ℤ)) * z ^ (a : ℤ) := by rw [← h1]
        _ = 1 := by rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
    have h2 : z ^ (2 * a) = 1 := by
      rw [← h3, ← zpow_add₀ hz, ← zpow_natCast]; congr 1; push_cast; ring
    exact grid_pow_ne_one hK hω k (2 * a) (by omega) h2
  unfold JonesRec.Engine.qint
  refine div_ne_zero ?_ ?_
  · exact hne (2 * j) (by omega)
  · have := hne 2 (by norm_num); exact_mod_cast this

/-- **Grid genericity, raw form.**  For every bound `L` (for the engine at colour `n`, `L = 3n + 1` suffices), the
grid point `exp(i) ω^k` satisfies `∀ j, 1 ≤ j → j ≤ L → Engine.qint (exp(i) ω^k) j ≠ 0`. -/
theorem grid_generic {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (k L : ℕ) :
    ∀ j, 1 ≤ j → j ≤ L → JonesRec.Engine.qint (exp I * ω ^ k) j ≠ 0 :=
  fun j hj _ => grid_qint_ne_zero hK hω k j hj

/-- The grid point `exp(i) ω^k` is nonzero (so it is a unit, `gridPt`). -/
theorem exp_I_mul_pow_ne_zero {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (k : ℕ) :
    exp I * ω ^ k ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (hω.ne_zero (by omega)))

end JonesRec.Recon

#print axioms JonesRec.Recon.coeff_dft
#print axioms JonesRec.Recon.abs_coeff_le_of_grid
#print axioms JonesRec.Recon.abs_coeff_le_of_expGrid
#print axioms JonesRec.Recon.grid_pow_ne_one
#print axioms JonesRec.Recon.grid_qint_ne_zero
#print axioms JonesRec.Recon.grid_generic
