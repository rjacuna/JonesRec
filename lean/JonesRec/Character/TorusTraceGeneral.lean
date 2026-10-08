import JonesRec.Character.TorusTrace

/-! Degree and central-element identities for every odd two-strand torus
trace equation, extending the explicitly expanded T(2,9) calculation. -/
set_option maxHeartbeats 2000000

namespace JonesRec.Character.TorusTrace
open Polynomial Riley

theorem equation_monic_degree {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (equation R n).Monic ∧ (equation R n).natDegree=n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [equation]
  | one =>
    constructor
    · change (X-1 : R[X]).Monic; monicity!
    · change (X-1 : R[X]).natDegree=1; compute_degree!
  | more n ih0 ih1 =>
    have hd : (X * equation R (n+1)).natDegree=n+2 := by
      rw [natDegree_X_mul ih1.1.ne_zero,ih1.2]
    have hl : (equation R n).degree < (X * equation R (n+1)).degree := by
      rw [degree_eq_natDegree ih0.1.ne_zero,
        degree_eq_natDegree (monic_X.mul ih1.1).ne_zero,ih0.2,hd]
      exact_mod_cast (by omega : n<n+2)
    exact ⟨(monic_X.mul ih1.1).sub_of_left hl,
      (natDegree_sub_eq_left_of_natDegree_lt (by rw [ih0.2,hd]; omega)).trans hd⟩

theorem odd_power_identity {R : Type*} [CommRing R] (A : Mat R) (hA : A.det=1) (n : ℕ) :
    A^(2*n+1)+1 = (equation R n).eval (Matrix.trace A) • (A^n*(A+1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [equation]
  | one =>
    norm_num only [Nat.mul_one,Nat.reduceAdd,pow_one,equation,eval_sub,eval_X,eval_one]
    rw [powers A hA 1]
    norm_num only [pow_one]
    simp only [mul_add,mul_one,←pow_two,quadratic,hA,one_smul]
    module
  | more n ih0 ih1 =>
    symm
    calc
      _ = Matrix.trace A • (A * ((equation R (n+1)).eval (Matrix.trace A) •
          (A^(n+1)*(A+1)))) - A^2 * ((equation R n).eval (Matrix.trace A) • (A^n*(A+1))) := by
        simp only [equation,eval_sub,eval_mul,eval_X,mul_smul_comm,←mul_assoc,←pow_succ',←pow_add]
        rw [show 2+n=n+2 by omega]
        module
      _ = Matrix.trace A • (A*(A^(2*(n+1)+1)+1)) - A^2*(A^(2*n+1)+1) := by rw [←ih0,←ih1]
      _ = (A^2+1)*(A^(2*(n+1)+1)+1)-A^2*(A^(2*n+1)+1) := by
        rw [←smul_mul_assoc]
        congr 2
        rw [quadratic,hA,one_smul]
        module
      _ = A^(2*(n+2)+1)+1 := by
        simp only [mul_add,add_mul,mul_one,one_mul,←pow_add]
        rw [show 2+(2*n+2+1)=2*n+2*2+1 by omega,
          show 2+(2*n+1)=2*n+2+1 by omega]
        abel

theorem odd_power_of_root {R : Type*} [CommRing R] (A : Mat R) (hA : A.det=1)
    (n : ℕ) (hz : (equation R n).eval (Matrix.trace A)=0) : A^(2*n+1) = -1 := by
  have he := odd_power_identity A hA n
  rw [hz,zero_smul] at he
  exact eq_neg_of_add_eq_zero_left he


theorem equation_coprime_previous {R : Type*} [CommRing R] (n : ℕ) :
    IsCoprime (equation R (n+1)) (equation R n) := by
  induction n with
  | zero => exact isCoprime_one_right
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨-b,a+b*X,?_⟩
    change -b*(X*equation R (n+1)-equation R n)+(a+b*X)*equation R (n+1)=1
    linear_combination h

theorem equation_derivative {R : Type*} [CommRing R] (n : ℕ) :
    (X^2-4)*(equation R (n+1)).derivative =
      (((n:R[X])+1)*X+1)*equation R (n+1)-(2*((n:R[X])+1)+1)*equation R n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [equation]; ring
  | one => norm_num [equation]; ring
  | more n ih0 ih1 =>
    have hr : equation R (n+2)=X*equation R (n+1)-equation R n := rfl
    push_cast at *
    change (X^2-4)*(X*equation R (n+2)-equation R (n+1)).derivative =
      ((((n+2:R[X]))+1)*X+1)*(X*equation R (n+2)-equation R (n+1))-
        (2*(((n+2:R[X]))+1)+1)*equation R (n+2)
    rw [derivative_sub,derivative_mul,derivative_X]
    push_cast at *
    linear_combination X*ih1-ih0+(2*n+3)*hr

theorem equation_separable {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    (equation K n).Separable := by
  cases n with
  | zero => simpa [equation] using (separable_one : (1 : K[X]).Separable)
  | succ n =>
    obtain ⟨a,b,h⟩ := equation_coprime_previous (R:=K) n
    have hd := equation_derivative (R:=K) n
    apply separable_of_scaled_bezout (equation K (n+1))
      ((2*((n:K[X])+1)+1)*a+b*(((n:K[X])+1)*X+1)) (-b*(X^2-4)) (2*((n:K)+1)+1)
      (by exact_mod_cast (by omega : 2*(n+1)+1 ≠ 0))
    simp only [map_add,map_mul,map_natCast,map_one,map_ofNat]
    linear_combination (2*(n+1)+1)*h-b*hd

theorem equation_roots_card (n : ℕ) :
    Fintype.card ((equation ℂ n).rootSet ℂ) = n := by
  rw [Polynomial.card_rootSet_eq_natDegree (equation_separable n) (IsAlgClosed.splits _),
    (equation_monic_degree n).2]

end JonesRec.Character.TorusTrace
#print axioms JonesRec.Character.TorusTrace.equation_monic_degree
#print axioms JonesRec.Character.TorusTrace.odd_power_of_root

#print axioms JonesRec.Character.TorusTrace.equation_roots_card
