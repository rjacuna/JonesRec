import JonesRec.Holonomic.ProperMultivariateEnvelope
import JonesRec.Holonomic.ProperEnvelopeBudget

/-! A concrete source compiler for products of reciprocal factorials of
affine integer forms. Every shifted source term gets a polynomial numerator
with one common clearing factor and one common envelope, including zeros.
The coordinate-degree budget is computed from slopes and shift-box sides. -/
namespace JonesRec.Holonomic.ReciprocalProduct
open MvPolynomial
variable {K α : Type*} [Field K] {r : ℕ}

noncomputable def source (v : K) (I : Finset α) (a : α → AffineIndex r) : Seq r K :=
  fun n => ∏ t ∈ I, QSeries.rf v ((a t).eval n)

noncomputable def numerator (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) : MvPolynomial (Fin r) K :=
  ∏ t ∈ I, MultivariateEnvelope.commonPolynomial v
    (AffineMonomial.positive v (a t)) (AffineMonomial.negative (a t))
    ((a t).shiftLower bound) ((a t).linear s) ((a t).shiftUpper bound)

noncomputable def envelope (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n : Index r) : K :=
  ∏ t ∈ I, QSeries.rf v ((a t).eval n + (a t).shiftUpper bound)

noncomputable def clearing (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n : Index r) : K :=
  ∏ t ∈ I, ((v-v⁻¹) *
    eval (fun j => v ^ (n j)) (AffineMonomial.positive v (a t)) *
    eval (fun j => v ^ (n j)) (AffineMonomial.negative (a t))) ^
      ((a t).shiftUpper bound - (a t).shiftLower bound).toNat

/-- Exact interpretation of the generated numerator. Neither the source
nor its common envelope is assumed nonzero. -/
theorem numerator_source (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (n s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    eval (fun j => v ^ (n j)) (numerator v I a bound s) * envelope v I a bound n =
      clearing v I a bound n * source v I a (n+s) := by
  have h := MultivariateEnvelope.product_commonPolynomial_rf I v hv hd hq
    (fun t => AffineMonomial.positive v (a t))
    (fun t => AffineMonomial.negative (a t)) (fun j => v ^ (n j))
    (fun t => (a t).eval n) (fun t => (a t).shiftLower bound)
    (fun t => (a t).linear s) (fun t => (a t).shiftUpper bound)
    (fun t _ => AffineMonomial.positive_eval v hv (a t) n)
    (fun t _ => ((a t).linear_box_bounds bound s hs).1)
    (fun t _ => ((a t).linear_box_bounds bound s hs).2)
  simpa only [numerator, envelope, clearing, source, AffineIndex.eval_add] using h

/-- Computed coordinate-degree budget: linear in all shift-box side lengths. -/
theorem numerator_degree (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (j : Fin r) :
    (numerator v I a bound s).degreeOf j ≤
      ∑ t ∈ I, ((a t).shiftUpper bound - (a t).shiftLower bound).toNat *
        (2 * ((a t).coeff j).natAbs) := by
  apply (MultivariateEnvelope.product_commonPolynomial_degree I v
    (fun t => AffineMonomial.positive v (a t))
    (fun t => AffineMonomial.negative (a t))
    (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)
    (fun t => (a t).shiftUpper bound)
    (fun t _ => ((a t).linear_box_bounds bound s hs).1)
    (fun t _ => ((a t).linear_box_bounds bound s hs).2) j).trans
  apply Finset.sum_le_sum
  intro t _
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (AffineMonomial.pair_degree v (a t) j))

theorem clearing_ne_zero (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (n : Index r) :
    clearing v I a bound n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro t _
  apply pow_ne_zero
  have hn : eval (fun j => v ^ (n j)) (AffineMonomial.negative (a t)) ≠ 0 := by
    rw [AffineMonomial.negative, AffineMonomial.monomialOf_eval v hv]
    exact zpow_ne_zero _ hv
  have hp : eval (fun j => v ^ (n j)) (AffineMonomial.positive v (a t)) ≠ 0 := by
    rw [AffineMonomial.positive_eval v hv]
    exact mul_ne_zero (zpow_ne_zero _ hv) hn
  exact mul_ne_zero (mul_ne_zero hd hp) hn

theorem width_nat (a : AffineIndex r) (bound : Fin r → ℕ) :
    (a.shiftUpper bound-a.shiftLower bound).toNat =
      ∑ j, (a.coeff j).natAbs * bound j := by
  have h := a.shift_width bound
  have hn : 0 ≤ a.shiftUpper bound-a.shiftLower bound := by
    rw [h]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (Int.natCast_nonneg _))
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.toNat_of_nonneg hn]
  simpa only [Int.natCast_natAbs] using h

/-- The bound is explicitly linear in the chosen box widths. -/
theorem numerator_degree_linear (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (j : Fin r) :
    (numerator v I a bound s).degreeOf j ≤
      ∑ t ∈ I, (∑ l, ((a t).coeff l).natAbs * bound l) *
        (2 * ((a t).coeff j).natAbs) := by
  simpa only [width_nat] using numerator_degree v I a bound s hs j

/-- A polynomial numerator relation transfers to the shifted source without
dividing by a source value or an envelope. Only the proved nonzero monomial
clearing factor is cancelled. -/
theorem source_relation {ι : Type*} (S : Finset ι) (v : K)
    (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ)
    (shifts : ι → Index r) (c : ι → K)
    (hs : ∀ i ∈ S, ∀ j, 0 ≤ shifts i j ∧ shifts i j ≤ (bound j : ℤ))
    (hpoly : ∑ i ∈ S, c i • numerator v I a bound (shifts i) = 0) (n : Index r) :
    ∑ i ∈ S, c i * source v I a (n+shifts i) = 0 := by
  have hp := congrArg (eval (fun j => v ^ (n j))) hpoly
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, eval_mul, eval_C, map_zero] at hp
  have hz := congrArg (fun z : K => z * envelope v I a bound n) hp
  rw [Finset.sum_mul, zero_mul] at hz
  have hc : clearing v I a bound n *
      (∑ i ∈ S, c i * source v I a (n+shifts i)) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, numerator_source v hv hd hq I a bound n (shifts i) (hs i hi)]
    ring
  exact (mul_eq_zero.mp hc).resolve_left (clearing_ne_zero v hv hd I a bound n)

/-- Polynomial coefficient version, used after the external Q-variable is
separated from the internal variables for the dimension argument. Evaluation
is a total ring homomorphism; no rational function is evaluated at a pole. -/
theorem source_polynomial_relation {ι : Type*} (S : Finset ι) (v : K)
    (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ)
    (shifts : ι → Index r) (c : ι → MvPolynomial (Fin r) K)
    (hs : ∀ i ∈ S, ∀ j, 0 ≤ shifts i j ∧ shifts i j ≤ (bound j : ℤ))
    (hpoly : ∑ i ∈ S, c i * numerator v I a bound (shifts i) = 0) (n : Index r) :
    ∑ i ∈ S, eval (fun j => v ^ (n j)) (c i) * source v I a (n+shifts i) = 0 := by
  have hp := congrArg (eval (fun j => v ^ (n j))) hpoly
  simp only [map_sum, eval_mul, map_zero] at hp
  have hz := congrArg (fun z : K => z * envelope v I a bound n) hp
  rw [Finset.sum_mul, zero_mul] at hz
  have hc : clearing v I a bound n *
      (∑ i ∈ S, eval (fun j => v ^ (n j)) (c i) * source v I a (n+shifts i)) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, numerator_source v hv hd hq I a bound n (shifts i) (hs i hi)]
    ring
  exact (mul_eq_zero.mp hc).resolve_left (clearing_ne_zero v hv hd I a bound n)

end JonesRec.Holonomic.ReciprocalProduct
