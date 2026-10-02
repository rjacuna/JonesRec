import JonesRec.Holonomic.RacahSource52
import JonesRec.Engine.RacahNewtonExpansion
import JonesRec.QSeries.RacahNewtonFactorialTerm
/-! The actual 5_2 braid source in the proved Newton basis. This source
identity still precedes the twisted-sum Gaussian transformation. -/
namespace JonesRec.Holonomic.NewtonSource52
open Engine Engine.Plat QSeries.RacahNewton
open scoped Classical
set_option maxHeartbeats 1000000

noncomputable def parameter : RatFunc ℚ := RatFunc.X^(-4 : ℤ)
noncomputable def summand (n y e : ℕ) : RatFunc ℚ :=
  (series parameter (parameter^(y/2)) (parameter^(e/2)) (parameter^n) n *
    (twist RatFunc.X n n e true)^2 * loop RatFunc.X e * loop RatFunc.X y) /
    (loop RatFunc.X n * (twist RatFunc.X n n y true)^3)

private theorem parameter_eq : ((RatFunc.X : RatFunc ℚ)^2)⁻¹^2 = parameter := by
  unfold parameter
  simp only [zpow_neg,← inv_pow,← pow_mul]
  norm_num
  rfl

/-- Apply the all-color tetrahedron expansion to each actual source pair. -/
theorem summand_eq (n y e : ℕ) (hy : y ∈ chY n n n) (he : e ∈ chE n n n) :
    RacahSource52.summand n y e = summand n y e := by
  have hY := (mem_chY.mp hy).1
  have hE := mem_chE.mp he
  have hy2 : y=2*(y/2) := by omega
  have he2 : e=2*(e/2) := by omega
  have hc : y/2 ≤ n := by omega
  have hd : e/2 ≤ n := by omega
  have hr := tet_newton_expansion (RatFunc.X : RatFunc ℚ) n (y/2) (e/2) hc hd
  rw [parameter_eq,← hy2,← he2] at hr
  have ht : tet RatFunc.X n n y n n e /
      (theta RatFunc.X n n y * theta RatFunc.X n n e) =
      series parameter (parameter^(y/2)) (parameter^(e/2)) (parameter^n) n /
        loop RatFunc.X n := by
    apply (eq_div_iff (StandardCup.loop_ne n)).mpr
    rw [mul_comm]
    exact hr
  unfold RacahSource52.summand summand
  calc
    _ = ((tet RatFunc.X n n y n n e /
          (theta RatFunc.X n n y * theta RatFunc.X n n e)) *
          (twist RatFunc.X n n e true)^2 * loop RatFunc.X e * loop RatFunc.X y) /
          (twist RatFunc.X n n y true)^3 := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [ht]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- Exact all-color source identity for the actual 5_2 Jones sequence. -/
theorem jones_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p52 n =
      ((chY n n n).map fun y =>
        ((chE n n n).map fun e => summand n y e).sum).sum *
        RatFunc.X^(-((5 : ℤ)*n*(n+2))) / qint RatFunc.X (n+1) := by
  rw [RacahSource52.jones_source]
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact summand_eq n y e hy he

noncomputable def factorialSummand (n y e : ℕ) : RatFunc ℚ :=
  ((∑ k ∈ Finset.range (min (y/2) (e/2)+1),
      (-1)^k * QSeries.qfac (RatFunc.X^2) (y/2+k) *
      QSeries.qfac (RatFunc.X^2) (e/2+k) *
      QSeries.qfac (RatFunc.X^2) (n-k) * QSeries.qfac (RatFunc.X^2) (n+1) /
      (QSeries.qfac (RatFunc.X^2) (y/2-k) * QSeries.qfac (RatFunc.X^2) (e/2-k) *
        (QSeries.qfac (RatFunc.X^2) k)^2 * QSeries.qfac (RatFunc.X^2) n *
        QSeries.qfac (RatFunc.X^2) (n+k+1))) *
    (twist RatFunc.X n n e true)^2 * loop RatFunc.X e * loop RatFunc.X y) /
    (loop RatFunc.X n * (twist RatFunc.X n n y true)^3)

/-- All-color factorial conversion of each admissible actual source pair. -/
theorem summand_factorial (n y e : ℕ) (hy : y ∈ chY n n n) (he : e ∈ chE n n n) :
    summand n y e = factorialSummand n y e := by
  have hY := (mem_chY.mp hy).1
  have hE := mem_chE.mp he
  have hc : y/2 ≤ n := by omega
  have hd : e/2 ≤ n := by omega
  letI : Ore.QGeneric ((RatFunc.X : RatFunc ℚ)^2) := generic_power RatFunc.X 2 (by omega)
  have hp : ((RatFunc.X : RatFunc ℚ)^2)^(-2 : ℤ) = parameter := by
    have h := parameter_eq
    norm_num only [zpow_neg, zpow_natCast, inv_pow] at h ⊢
    exact h
  have hf := series_factorial ((RatFunc.X : RatFunc ℚ)^2) n (y/2) (e/2) hc hd
  rw [hp] at hf
  unfold summand factorialSummand
  rw [hf]

/-- Exact factorial source for the braid-defined Jones sequence, for every color. -/
theorem jones_factorial_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p52 n =
      ((chY n n n).map fun y =>
        ((chE n n n).map fun e => factorialSummand n y e).sum).sum *
        RatFunc.X^(-((5 : ℤ)*n*(n+2))) / qint RatFunc.X (n+1) := by
  rw [jones_source]
  congr 2
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact summand_factorial n y e hy he

#print axioms summand_eq
#print axioms jones_source
#print axioms jones_factorial_source
end JonesRec.Holonomic.NewtonSource52
