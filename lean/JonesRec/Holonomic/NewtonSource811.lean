import JonesRec.Holonomic.RacahSource811
import JonesRec.Engine.RacahNewtonExpansion
import JonesRec.QSeries.RacahNewtonFactorialTerm

/-! Each of 8_11's three actual Racah edges in the finite Newton kernel.
This transformation is uniform in the outer color and both channel labels. -/
namespace JonesRec.Holonomic.NewtonSource811
open Engine Engine.Plat QSeries QSeries.RacahNewton
open scoped Classical
set_option maxHeartbeats 4000000

noncomputable def edgeWeight {K : Type*} [Field K] (v : K) (n k : ℕ) : K :=
  (-1)^k*qfac v (n-k)/((qfac v k)^2*qfac v (n+k+1))

noncomputable def labelFactor {K : Type*} [Field K] (v : K) (c k : ℕ) : K :=
  qfac v (c+k)*rf v ((c : ℤ)-k)

noncomputable def kernel {K : Type*} [Field K] (v : K) (n c e : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), edgeWeight v n k*labelFactor v c k*labelFactor v e k

private theorem parameter_eq : ((RatFunc.X : RatFunc ℚ)^2)⁻¹^2 =
    (RatFunc.X^2)^(-2 : ℤ) := by
  simp only [zpow_neg,zpow_natCast,inv_pow]
  rfl

/-- The normalized actual recoupling coefficient in its Newton series. -/
theorem normalized_newton (n c e : ℕ) (hc : c ≤ n) (he : e ≤ n) :
    RacahSource811.normalized n (2*c) (2*e) =
      series ((RatFunc.X^2)^(-2 : ℤ)) (((RatFunc.X^2)^(-2 : ℤ))^c)
        (((RatFunc.X^2)^(-2 : ℤ))^e) (((RatFunc.X^2)^(-2 : ℤ))^n) n /
          loop RatFunc.X n := by
  apply (eq_div_iff (StandardCup.loop_ne n)).mpr
  rw [mul_comm]
  unfold RacahSource811.normalized
  have h := tet_newton_expansion (RatFunc.X : RatFunc ℚ) n c e hc he
  rwa [parameter_eq] at h

theorem labelFactor_support {K : Type*} [Field K] (v : K) (c k : ℕ) (h : c < k) :
    labelFactor v c k = 0 := by
  unfold labelFactor rf
  rw [if_pos (by omega),mul_zero]

theorem labelFactor_ratio {K : Type*} [Field K] (v : K) (c k : ℕ) (h : k ≤ c) :
    labelFactor v c k = qfac v (c+k)/qfac v (c-k) := by
  unfold labelFactor rf
  rw [if_neg (by omega),show ((c : ℤ)-k).toNat=c-k by omega]
  rw [div_eq_mul_inv]

/-- Reciprocal factorials retain the actual support at every index. -/
theorem kernel_supported {K : Type*} [Field K] (v : K) (n c e : ℕ)
    (hc : c ≤ n) (he : e ≤ n) :
    kernel v n c e =
      ∑ k ∈ Finset.range (min c e+1), edgeWeight v n k*labelFactor v c k*labelFactor v e k := by
  unfold kernel
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hsmall
  have h : min c e < k := by simp only [Finset.mem_range] at hsmall; omega
  by_cases hck : c < k
  · rw [labelFactor_support v c k hck,mul_zero,zero_mul]
  · rw [labelFactor_support v e k (by omega),mul_zero]

/-- An actual edge equals its regular factorial kernel for every color. -/
theorem normalized_kernel (n c e : ℕ) (hc : c ≤ n) (he : e ≤ n) :
    RacahSource811.normalized n (2*c) (2*e) =
      (-1)^n*kernel (RatFunc.X^2) n c e := by
  let v : RatFunc ℚ := RatFunc.X^2
  letI : Ore.QGeneric v := generic_power RatFunc.X 2 (by omega)
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hn : qn v ((n : ℤ)+1) ≠ 0 := by
    simpa using quantum_generic v (n+1) (n+1) (by omega) le_rfl
  rw [normalized_newton n c e hc he,series_factorial _ n c e hc he,
    Table.engine_loop_eq,kernel_supported _ n c e hc he,
    Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ min c e := by have := Finset.mem_range.mp hk; omega
  rw [labelFactor_ratio _ c k (by omega),labelFactor_ratio _ e k (by omega)]
  change ((-1)^k*qfac v (c+k)*qfac v (e+k)*qfac v (n-k)*qfac v (n+1) /
      (qfac v (c-k)*qfac v (e-k)*(qfac v k)^2*qfac v n*qfac v (n+k+1))) /
        ((-1)^n*qn v ((n : ℤ)+1)) =
      (-1)^n*(edgeWeight v n k*(qfac v (c+k)/qfac v (c-k))*(qfac v (e+k)/qfac v (e-k)))
  rw [qfac_succ]
  unfold edgeWeight
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow,inv_neg_one]
  field_simp [hf (c-k),hf (e-k),hf k,hf n,hf (n+k+1),hn]

#print axioms normalized_newton
#print axioms kernel_supported
#print axioms normalized_kernel
end JonesRec.Holonomic.NewtonSource811
