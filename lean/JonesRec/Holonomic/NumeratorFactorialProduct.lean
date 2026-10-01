import JonesRec.Holonomic.NumeratorProductBoundary
import JonesRec.Holonomic.ReciprocalRelation

/-! Actual affine numerator-factorial products, with polynomial shift
numerators and an explicit boundary correction on the entire lattice. -/
namespace JonesRec.Holonomic.NumeratorFactorialProduct
open MvPolynomial
variable {K α : Type*} [Field K] [DecidableEq α] {r : ℕ}

noncomputable def source (v : K) (I : Finset α) (a : α → AffineIndex r) : Seq r K :=
  fun n => ∏ t ∈ I, factorialZ v ((a t).eval n)
noncomputable def numerator (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r) :=
  ∏ t ∈ I, NumeratorProductBoundary.commonPolynomial v
    (AffineMonomial.positive v (a t)) (AffineMonomial.negative (a t))
    ((a t).shiftLower bound) ((a t).linear s) ((a t).shiftUpper bound)
noncomputable def envelope (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n : Index r) :=
  ∏ t ∈ I, factorialZ v ((a t).eval n + (a t).shiftLower bound)
noncomputable def boundary (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (n s : Index r) :=
  NumeratorProductBoundary.boundary v I (fun t => (a t).eval n)
    (fun t => (a t).shiftLower bound) (fun t => (a t).linear s)

theorem numerator_source (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ) (n s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    eval (fun j => v ^ n j) (numerator v I a bound s) * envelope v I a bound n =
      ReciprocalProduct.clearing v I a bound n *
        (source v I a (n+s) - boundary v I a bound n s) := by
  simpa only [numerator, envelope, source, boundary, ReciprocalProduct.clearing,
    AffineIndex.eval_add] using
    NumeratorProductBoundary.product_commonPolynomial v hv hd I
      (fun t => AffineMonomial.positive v (a t)) (fun t => AffineMonomial.negative (a t))
      (fun j => v ^ n j) (fun t => (a t).eval n) (fun t => (a t).shiftLower bound)
      (fun t => (a t).linear s) (fun t => (a t).shiftUpper bound)
      (fun t _ => AffineMonomial.positive_eval v hv (a t) n)
      (fun t _ => ((a t).linear_box_bounds bound s hs).1)
      (fun t _ => ((a t).linear_box_bounds bound s hs).2)

theorem numerator_degree_uniform (v : K) (I : Finset α) (a : α → AffineIndex r)
    (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ))
    (H : ℕ) (hH : ∀ j, bound j ≤ H) (j : Fin r) :
    (numerator v I a bound s).degreeOf j ≤ ReciprocalProduct.slopeComplexity I a * H := by
  apply (degreeOf_prod_le j _ _).trans
  rw [ReciprocalProduct.slopeComplexity, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  apply (NumeratorProductBoundary.commonPolynomial_degree v _ _ _ _ _
    ((a t).linear_box_bounds bound s hs).1 ((a t).linear_box_bounds bound s hs).2 j).trans
  have hp := AffineMonomial.pair_degree v (a t) j
  rw [ReciprocalProduct.width_nat]
  have hw : (∑ l, ((a t).coeff l).natAbs * bound l) ≤
      (∑ l, ((a t).coeff l).natAbs) * H := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_left _ (hH l))
  have hj : ((a t).coeff j).natAbs ≤ ∑ l, ((a t).coeff l).natAbs :=
    Finset.single_le_sum (f := fun l => ((a t).coeff l).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  calc
    _ ≤ ((∑ l, ((a t).coeff l).natAbs) * H) *
        (2 * (∑ l, ((a t).coeff l).natAbs)) :=
      Nat.mul_le_mul hw (Nat.mul_le_mul_left 2 (hp.trans hj))
    _ = _ := by ring

/-- Every polynomial relation among the concrete numerators transfers to
an exact inhomogeneous source relation. The right side is retained. -/
theorem source_polynomial_relation {ι : Type*} (S : Finset ι) (v : K)
    (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (I : Finset α) (a : α → AffineIndex r) (bound : Fin r → ℕ)
    (shifts : ι → Index r) (c : ι → MvPolynomial (Fin r) K)
    (hs : ∀ i ∈ S, ∀ j, 0 ≤ shifts i j ∧ shifts i j ≤ (bound j : ℤ))
    (hpoly : ∑ i ∈ S, c i * numerator v I a bound (shifts i) = 0) (n : Index r) :
    (∑ i ∈ S, eval (fun j => v ^ n j) (c i) * source v I a (n+shifts i)) =
      ∑ i ∈ S, eval (fun j => v ^ n j) (c i) * boundary v I a bound n (shifts i) := by
  have hp := congrArg (eval (fun j => v ^ n j)) hpoly
  simp only [map_sum, eval_mul, map_zero] at hp
  have hz := congrArg (fun z : K => z * envelope v I a bound n) hp
  rw [Finset.sum_mul, zero_mul] at hz
  have hc : ReciprocalProduct.clearing v I a bound n *
      (∑ i ∈ S, eval (fun j => v ^ n j) (c i) *
        (source v I a (n+shifts i) - boundary v I a bound n (shifts i))) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_assoc, numerator_source v hv hd I a bound n (shifts i) (hs i hi)]
    ring
  have hzero := (mul_eq_zero.mp hc).resolve_left (ReciprocalProduct.clearing_ne_zero v hv hd I a bound n)
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hzero

end JonesRec.Holonomic.NumeratorFactorialProduct
#print axioms JonesRec.Holonomic.NumeratorFactorialProduct.numerator_source
#print axioms JonesRec.Holonomic.NumeratorFactorialProduct.source_polynomial_relation
