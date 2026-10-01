import JonesRec.Holonomic.QuantitativeGeneratingSpecialization
import JonesRec.Holonomic.ExternalBoundary

/-! Explicit polynomial budgets for finite external boundary exceptions.
The outer variable is Q and the inner variable is the distinguished base A. -/
namespace JonesRec.Holonomic
open Polynomial
noncomputable section
variable {R : Type*} [Field R]

def exceptionalBasePolynomial (M : ℕ) (S : Finset ℕ) : R[X][X] :=
  ∏ n ∈ S, (X - C ((X : R[X])^(M*n)))

lemma exceptionalBasePolynomial_monic (M : ℕ) (S : Finset ℕ) :
    (exceptionalBasePolynomial (R:=R) M S).Monic := by
  exact monic_prod_of_monic _ _ (fun n _ => monic_X_sub_C _)

lemma exceptionalBasePolynomial_Qdegree (M : ℕ) (S : Finset ℕ) :
    (exceptionalBasePolynomial (R:=R) M S).natDegree ≤ S.card := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ S, 1 := Finset.sum_le_sum (fun _ _ => natDegree_X_sub_C_le _)
    _ = S.card := by simp

lemma exceptionalBasePolynomial_Adegree (M : ℕ) (S : Finset ℕ) (j : ℕ) :
    ((exceptionalBasePolynomial (R:=R) M S).coeff j).natDegree ≤ ∑ n ∈ S, M*n := by
  have hswap : (Bivariate.swap (exceptionalBasePolynomial (R:=R) M S)).natDegree ≤
      ∑ n ∈ S, M*n := by
    rw [exceptionalBasePolynomial,map_prod]
    apply (natDegree_prod_le _ _).trans
    apply Finset.sum_le_sum
    intro n hn
    simp only [map_sub,Bivariate.swap_Y,Bivariate.swap_C,Polynomial.map_pow,Polynomial.map_X]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · simpa using natDegree_X_pow_le (R:=R[X]) (M*n)
  have hh := swap_coeff_natDegree_le (Bivariate.swap (exceptionalBasePolynomial (R:=R) M S)) j
  simpa only [Bivariate.swap_swap_apply] using hh.trans hswap

variable {K : Type*} [Field K]
lemma exceptionalBasePolynomial_map (M : ℕ) (S : Finset ℕ) :
    (exceptionalBasePolynomial (R:=K) M S).map (algebraMap K[X] (RatFunc K)) =
      exceptionalPolynomial ((algebraMap K[X] (RatFunc K) X)^M) S := by
  rw [exceptionalBasePolynomial,exceptionalPolynomial,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro n hn
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  congr 1
  rw [map_pow,pow_mul]

/-- An explicit prefix annihilator has E-order zero, Q-degree at most T+1,
and A-coefficient degree at most M times the sum of indices in that prefix.
Its exact identity is proved from finite support, without a recurrence input. -/
theorem finite_prefix_annihilator_bidegree (M T : ℕ) (F : ℕ → RatFunc K)
    (hf : ∀ n, T < n → F n = 0) :
    ∃ p : K[X][X], p ≠ 0 ∧ p.natDegree ≤ T+1 ∧
      (∀ j, (p.coeff j).natDegree ≤ ∑ n ∈ Finset.range (T+1), M*n) ∧
      ∀ n, (p.map (algebraMap K[X] (RatFunc K))).eval
        (((algebraMap K[X] (RatFunc K) X)^M)^n) * F n = 0 := by
  let S := Finset.range (T+1)
  let p := exceptionalBasePolynomial (R:=K) M S
  refine ⟨p,(exceptionalBasePolynomial_monic M S).ne_zero,?_,?_,?_⟩
  · simpa [S] using exceptionalBasePolynomial_Qdegree (R:=K) M S
  · exact exceptionalBasePolynomial_Adegree M S
  · rw [exceptionalBasePolynomial_map]
    apply exceptionalPolynomial_annihilates
    intro n hn
    apply Finset.mem_range.mpr
    by_contra h
    exact hn (hf n (by omega))

/-- The concrete external-only atom is a finite-prefix sequence; the boundary
weight can be arbitrary because the affine defect vanishes pointwise. -/
theorem external_atom_annihilator_bidegree (M : ℕ) (v : RatFunc K)
    {r : ℕ} (a : AffineIndex (r+1))
    (hi : ∀ j : Fin r, a.coeff j.succ = 0) (he : a.coeff 0 ≠ 0)
    (lower offset : ℤ) (hl : lower ≤ offset) (w : ℕ → Index r → RatFunc K) :
    ∃ p : K[X][X], p ≠ 0 ∧
      p.natDegree ≤ a.constant.natAbs+lower.natAbs+offset.natAbs+1 ∧
      (∀ j, (p.coeff j).natDegree ≤ ∑ n ∈ Finset.range
        (a.constant.natAbs+lower.natAbs+offset.natAbs+1), M*n) ∧
      ∀ n, (p.map (algebraMap K[X] (RatFunc K))).eval
        (((algebraMap K[X] (RatFunc K) X)^M)^n) *
        (∑ᶠ k : Index r, w n k*numeratorDefect v
          (a.eval (Fin.cons (n:ℤ) k)) lower offset) = 0 := by
  apply finite_prefix_annihilator_bidegree
  intro n hn
  apply finsum_eq_zero_of_forall_eq_zero
  intro k
  have hz : numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset = 0 := by
    rw [a.eval_external_only hi]
    by_contra hz
    exact Nat.not_lt_of_ge (external_defect_index_bound v a.constant (a.coeff 0)
      lower offset he hl n hz) hn
  rw [hz,mul_zero]

end
end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.external_atom_annihilator_bidegree
