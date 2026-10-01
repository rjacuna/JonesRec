import JonesRec.Holonomic.ProperMultivariateEnvelope

/-! Quadratic monomial phases, including the phases in crossing twists.
Their shift ratios are explicitly affine Laurent monomials. -/
namespace JonesRec.Holonomic

structure QuadraticIndex (r : ℕ) where
  affine : AffineIndex r
  matrix : Fin r → Fin r → ℤ

namespace QuadraticIndex
variable {r : ℕ}

def bilinear (a : QuadraticIndex r) (n s : Index r) : ℤ :=
  ∑ i, ∑ j, a.matrix i j * n i * s j

def eval (a : QuadraticIndex r) (n : Index r) : ℤ := a.affine.eval n + a.bilinear n n

theorem bilinear_add_left (a : QuadraticIndex r) (n s t : Index r) :
    a.bilinear (n+s) t = a.bilinear n t + a.bilinear s t := by
  simp [bilinear, mul_add, add_mul, Finset.sum_add_distrib]

theorem bilinear_add_right (a : QuadraticIndex r) (n s t : Index r) :
    a.bilinear n (s+t) = a.bilinear n s + a.bilinear n t := by
  simp [bilinear, mul_add, Finset.sum_add_distrib]

def shiftAffine (a : QuadraticIndex r) (s : Index r) : AffineIndex r where
  constant := a.affine.linear s + a.bilinear s s
  coeff i := ∑ j, (a.matrix i j + a.matrix j i) * s j

theorem shiftAffine_linear (a : QuadraticIndex r) (s n : Index r) :
    (a.shiftAffine s).linear n = a.bilinear n s + a.bilinear s n := by
  have h : a.bilinear s n = ∑ i, ∑ j, a.matrix j i * s j * n i := by
    unfold bilinear
    rw [Finset.sum_comm]
  rw [h]
  simp only [shiftAffine, AffineIndex.linear, bilinear, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_add (a : QuadraticIndex r) (n s : Index r) :
    a.eval (n+s) = a.eval n + (a.shiftAffine s).eval n := by
  have hs : (a.shiftAffine s).eval n =
      (a.affine.linear s + a.bilinear s s) + (a.bilinear n s + a.bilinear s n) := by
    rw [AffineIndex.eval, shiftAffine_linear]
    rfl
  rw [hs]
  simp only [eval, AffineIndex.eval_add, bilinear_add_left, bilinear_add_right]
  ring

noncomputable def phase {K : Type*} [Field K] (v : K) (a : QuadraticIndex r) : Seq r K :=
  fun n => v ^ a.eval n

theorem phase_shift {K : Type*} [Field K] (v : K) (hv : v ≠ 0)
    (a : QuadraticIndex r) (s : Index r) :
    ShiftIdentity (a.phase v) s (fun _ => 1)
      (fun n => v ^ (a.shiftAffine s).eval n) := by
  intro n
  simp only [phase, one_mul, eval_add, zpow_add₀ hv]
  exact mul_comm _ _

/-- Actual polynomial numerator/denominator for the shift quotient. -/
theorem phase_polynomial_shift {K : Type*} [Field K] (v : K) (hv : v ≠ 0)
    (a : QuadraticIndex r) (s n : Index r) :
    MvPolynomial.eval (fun j => v ^ n j) (AffineMonomial.negative (a.shiftAffine s)) *
      a.phase v (n+s) =
    MvPolynomial.eval (fun j => v ^ n j) (AffineMonomial.positive v (a.shiftAffine s)) *
      a.phase v n := by
  rw [AffineMonomial.positive_eval v hv]
  have h := a.phase_shift v hv s n
  simp only [one_mul] at h
  rw [h]
  ring

/-- Shift-box bounds for the affine exponent of the quotient. -/
theorem shiftAffine_coeff_bound (a : QuadraticIndex r) (bound : Fin r → ℕ)
    (s : Index r) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (i : Fin r) :
    |(a.shiftAffine s).coeff i| ≤
      ∑ j, |a.matrix i j + a.matrix j i| * (bound j : ℤ) := by
  change |∑ j, (a.matrix i j + a.matrix j i) * s j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (hs j).1]
  exact mul_le_mul_of_nonneg_left (hs j).2 (abs_nonneg _)

noncomputable def commonNumerator {K : Type*} [Field K]
    (v : K) (a : QuadraticIndex r) (s : Index r) (D : Fin r → ℕ) :
    MvPolynomial (Fin r) K :=
  MvPolynomial.C (v ^ (a.shiftAffine s).constant) *
    AffineMonomial.monomialOf (fun i => ((D i : ℤ) + (a.shiftAffine s).coeff i).toNat)

/-- All shift quotients can use one common monomial denominator. -/
theorem commonNumerator_eval {K : Type*} [Field K] (v : K) (hv : v ≠ 0)
    (a : QuadraticIndex r) (s n : Index r) (D : Fin r → ℕ)
    (hD : ∀ i, -(D i : ℤ) ≤ (a.shiftAffine s).coeff i) :
    MvPolynomial.eval (fun j => v ^ n j) (a.commonNumerator v s D) =
      v ^ (a.shiftAffine s).eval n *
        MvPolynomial.eval (fun j => v ^ n j) (AffineMonomial.monomialOf D) := by
  have ht : ∀ i, ((((D i : ℤ) + (a.shiftAffine s).coeff i).toNat : ℕ) : ℤ) =
      (D i : ℤ) + (a.shiftAffine s).coeff i := by intro i; have := hD i; omega
  simp only [commonNumerator, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    AffineMonomial.monomialOf_eval v hv, ht, ← zpow_add₀ hv,
    AffineIndex.eval, AffineIndex.linear, add_mul, Finset.sum_add_distrib]
  congr 1
  ring

theorem commonNumerator_degree {K : Type*} [Field K] (v : K)
    (a : QuadraticIndex r) (s : Index r) (D : Fin r → ℕ)
    (hD : ∀ i, (a.shiftAffine s).coeff i ≤ (D i : ℤ)) (i : Fin r) :
    (a.commonNumerator v s D).degreeOf i ≤ 2 * D i := by
  apply (MvPolynomial.degreeOf_C_mul_le _ i _).trans
  rw [AffineMonomial.monomialOf_degree]
  have := hD i
  omega

theorem phase_common_shift {K : Type*} [Field K] (v : K) (hv : v ≠ 0)
    (a : QuadraticIndex r) (s n : Index r) (D : Fin r → ℕ)
    (hD : ∀ i, -(D i : ℤ) ≤ (a.shiftAffine s).coeff i) :
    MvPolynomial.eval (fun j => v ^ n j) (AffineMonomial.monomialOf D) *
      a.phase v (n+s) =
    MvPolynomial.eval (fun j => v ^ n j) (a.commonNumerator v s D) * a.phase v n := by
  rw [commonNumerator_eval v hv a s n D hD]
  have h := a.phase_shift v hv s n
  simp only [one_mul] at h
  rw [h]
  ring

def shiftBudget (a : QuadraticIndex r) (bound : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j, (a.matrix i j + a.matrix j i).natAbs * bound j

theorem shiftBudget_bounds (a : QuadraticIndex r) (bound : Fin r → ℕ)
    (s : Index r) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (i : Fin r) :
    -(a.shiftBudget bound i : ℤ) ≤ (a.shiftAffine s).coeff i ∧
      (a.shiftAffine s).coeff i ≤ (a.shiftBudget bound i : ℤ) := by
  apply abs_le.mp
  have h := a.shiftAffine_coeff_bound bound s hs i
  simpa [shiftBudget, Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs] using h

theorem shiftBox_numerator_degree {K : Type*} [Field K] (v : K)
    (a : QuadraticIndex r) (bound : Fin r → ℕ) (s : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) (i : Fin r) :
    (a.commonNumerator v s (a.shiftBudget bound)).degreeOf i ≤
      2 * a.shiftBudget bound i :=
  a.commonNumerator_degree v s _ (fun j => (a.shiftBudget_bounds bound s hs j).2) i

theorem phase_shiftBox {K : Type*} [Field K] (v : K) (hv : v ≠ 0)
    (a : QuadraticIndex r) (bound : Fin r → ℕ) (s n : Index r)
    (hs : ∀ j, 0 ≤ s j ∧ s j ≤ (bound j : ℤ)) :
    MvPolynomial.eval (fun j => v ^ n j)
      (AffineMonomial.monomialOf (a.shiftBudget bound)) * a.phase v (n+s) =
    MvPolynomial.eval (fun j => v ^ n j)
      (a.commonNumerator v s (a.shiftBudget bound)) * a.phase v n :=
  a.phase_common_shift v hv s n _ (fun j => (a.shiftBudget_bounds bound s hs j).1)

theorem shiftBox_clearing_ne_zero {K : Type*} [Field K] (v : K) (hv : v ≠ 0)
    (a : QuadraticIndex r) (bound : Fin r → ℕ) (n : Index r) :
    MvPolynomial.eval (fun j => v ^ n j)
      (AffineMonomial.monomialOf (a.shiftBudget bound)) ≠ 0 := by
  rw [AffineMonomial.monomialOf_eval v hv]
  exact zpow_ne_zero _ hv

end QuadraticIndex
end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.QuadraticIndex.phase_polynomial_shift
#print axioms JonesRec.Holonomic.QuadraticIndex.phase_shiftBox
#print axioms JonesRec.Holonomic.QuadraticIndex.shiftBox_numerator_degree
