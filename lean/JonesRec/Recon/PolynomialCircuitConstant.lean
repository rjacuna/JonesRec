import JonesRec.Recon.PolynomialCircuitSplitSparse

namespace JonesRec.Recon.PolynomialCircuitConstant
open PolynomialCircuit PolynomialCircuitSplit PolynomialCircuitSplitSparse

def smartPow (a : Expr 3) (n : ℕ) : Expr 3 :=
  if n=0 then .int 1 else if isZero a then .int 0 else .pow a n

def constant : Expr 4 → Expr 3
  | .int c => .int c
  | .var i => if i=3 then .int 0 else .var ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
  | .add a b => smartAdd (constant a) (constant b)
  | .mul a b => smartMul (constant a) (constant b)
  | .pow a n => smartPow (constant a) n

variable {R : Type*} [CommRing R]
theorem eval_smartPow (xs : Fin 3 → R) (a : Expr 3) (n : ℕ) :
    eval xs (smartPow a n)=(eval xs a)^n := by
  by_cases hn : n=0
  · simp [smartPow,hn,eval]
  · cases a <;> simp [smartPow,hn,isZero,eval]
    split_ifs with hc
    · simp_all [eval]
    · rfl

theorem constant_sound (xs : Fin 3 → R) (e : Expr 4) :
    eval xs (constant e)=eval ![xs 0,xs 1,xs 2,0] e := by
  induction e with
  | int c => rfl
  | var i =>
      fin_cases i <;> simp [constant,eval]
  | add a b ha hb => simp only [constant,eval_smartAdd,eval,ha,hb]
  | mul a b ha hb => simp only [constant,eval_smartMul,eval,ha,hb]
  | pow a n ha => simp only [constant,eval_smartPow,eval,ha]

theorem constant_coefficient (xs : Fin 3 → R) (e : Expr 4) :
    eval xs (constant e)=(splitPolynomial xs e).coeff 0 := by
  rw [constant_sound,←splitPolynomial_eval]
  exact (Polynomial.coeff_zero_eq_eval_zero _).symm

#print axioms constant_coefficient
end JonesRec.Recon.PolynomialCircuitConstant
