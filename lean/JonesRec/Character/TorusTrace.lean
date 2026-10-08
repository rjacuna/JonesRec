import JonesRec.Character.RileyFamilyCharacters
import JonesRec.Character.SeparableCertificate

/-!
Trace equations for all T(2,2n+1) Schubert presentations. The matrix
identity is proved for arbitrary determinant-one pairs of equal trace.
-/
namespace JonesRec.Character.TorusTrace
open Polynomial Riley

noncomputable def equation (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => X-1
  | n+2 => X*equation R (n+1)-equation R n

theorem sandwich {R : Type*} [CommRing R] (A B : Mat R) :
    A*B*A = Matrix.trace (A*B) • A - A.det • B.adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Matrix.adjugate_fin_two,
      Fin.sum_univ_two] <;> ring

theorem adjugate_trace {R : Type*} [CommRing R] (A : Mat R) :
    A.adjugate = Matrix.trace A • 1 - A := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.adjugate_fin_two, Fin.sum_univ_two] <;> ring

theorem quadratic {R : Type*} [CommRing R] (A : Mat R) :
    A^2 = Matrix.trace A • A - A.det • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two,
      Fin.sum_univ_two] <;> ring

theorem powers {R : Type*} [CommRing R] (A : Mat R) (hA : A.det=1) (n : ℕ) :
    A^(n+2) = Matrix.trace A • A^(n+1)-A^n := by
  calc
    A^(n+2) = A^2*A^n := by rw [← pow_add]; congr 1; omega
    _ = (Matrix.trace A • A - 1)*A^n := by rw [quadratic, hA, one_smul]
    _ = Matrix.trace A • A^(n+1)-A^n := by
      rw [sub_mul, smul_mul_assoc, one_mul, ← pow_succ']

theorem first_difference {R : Type*} [CommRing R] (A B : Mat R)
    (hA : A.det=1) (hB : B.det=1) (ht : Matrix.trace A=Matrix.trace B) :
    A*B*A-B*A*B = (Matrix.trace (A*B)-1) • (A-B) := by
  rw [sandwich, sandwich, hA, hB, one_smul, one_smul,
    adjugate_trace, adjugate_trace, Matrix.trace_mul_comm B A, ht]
  module

theorem word_difference {R : Type*} [CommRing R] (A B : Mat R)
    (hA : A.det=1) (hB : B.det=1) (ht : Matrix.trace A=Matrix.trace B) (n : ℕ) :
    (A*B)^n*A-B*(A*B)^n = (equation R n).eval (Matrix.trace (A*B)) • (A-B) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [equation]
  | one => simpa [equation, mul_assoc] using first_difference A B hA hB ht
  | more n ih0 ih1 =>
    rw [powers (A*B) (by simp [hA,hB]) n]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    rw [show Matrix.trace (A*B) • ((A*B)^(n+1)*A) - (A*B)^n*A -
        (Matrix.trace (A*B) • (B*(A*B)^(n+1)) - B*(A*B)^n) =
        Matrix.trace (A*B) • ((A*B)^(n+1)*A-B*(A*B)^(n+1)) -
        ((A*B)^n*A-B*(A*B)^n) by module]
    rw [ih0, ih1]
    simp only [equation, eval_sub, eval_mul, eval_X]
    module

theorem relation_iff {K : Type*} [Field K] (A B : Mat K)
    (hA : A.det=1) (hB : B.det=1) (ht : Matrix.trace A=Matrix.trace B) (n : ℕ) :
    (A*B)^n*A = B*(A*B)^n ↔
      (equation K n).eval (Matrix.trace (A*B))=0 ∨ A=B := by
  rw [← sub_eq_zero, word_difference A B hA hB ht, smul_eq_zero, sub_eq_zero]

theorem equation_four {R : Type*} [CommRing R] :
    equation R 4 = X^4-X^3-3*X^2+2*X+1 := by
  norm_num [equation]; ring

theorem equation_four_factors {R : Type*} [CommRing R] :
    equation R 4 = (X-1)*(X^3-3*X-1) := by
  rw [equation_four]; ring

theorem equation_four_monic {R : Type*} [CommRing R] [Nontrivial R] :
    (equation R 4).Monic := by
  rw [equation_four]; monicity!

theorem equation_four_degree {R : Type*} [CommRing R] [Nontrivial R] :
    (equation R 4).natDegree=4 := by
  rw [equation_four]; compute_degree!

theorem equation_four_separable {K : Type*} [Field K] [CharZero K] :
    (equation K 4).Separable := by
  apply separable_of_scaled_bezout (equation K 4)
    (-8*X^2+2*X+7) (2*X^3-X^2-5*X+1) 9 (by norm_num)
  norm_num [equation_four, derivative_add, derivative_sub, derivative_mul,
    derivative_pow, derivative_X]
  norm_num only [map_ofNat]
  ring

theorem equation_four_roots_card :
    Fintype.card ((equation ℂ 4).rootSet ℂ) = 4 := by
  rw [Polynomial.card_rootSet_eq_natDegree equation_four_separable (IsAlgClosed.splits _),
    equation_four_degree]

/-- The central element in the nine-crossing torus case, before imposing
the trace equation. This is a polynomial matrix identity. -/
theorem ninth_power_identity {R : Type*} [CommRing R] (A : Mat R) (hA : A.det=1) :
    A^9+1 = (equation R 4).eval (Matrix.trace A) • (A^4*(A+1)) := by
  simp only [powers A hA, pow_zero, pow_one, equation_four,
    eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
  norm_num only [pow_one]
  simp only [sub_mul, mul_add, smul_mul_assoc, one_mul, mul_one]
  simp only [← pow_two, quadratic, hA, one_smul]
  module

theorem ninth_power_of_root {K : Type*} [CommRing K] (A : Mat K) (hA : A.det=1)
    (h : (equation K 4).eval (Matrix.trace A)=0) : A^9 = -1 := by
  have he := ninth_power_identity A hA
  rw [h, zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he

end JonesRec.Character.TorusTrace

#print axioms JonesRec.Character.TorusTrace.relation_iff
#print axioms JonesRec.Character.TorusTrace.equation_four_factors

#print axioms JonesRec.Character.TorusTrace.equation_four_roots_card
#print axioms JonesRec.Character.TorusTrace.ninth_power_of_root
