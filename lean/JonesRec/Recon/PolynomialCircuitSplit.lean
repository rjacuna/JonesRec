import JonesRec.Recon.PolynomialCircuit
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Coefficient extraction in the last of four circuit variables. The output
is a three-variable integer circuit; `Polynomial.ext` supplies the assembly.
This preserves the original expression and its syntactic degree bound. -/
namespace JonesRec.Recon.PolynomialCircuitSplit
open PolynomialCircuit

def sumExpr : List (Expr 3) → Expr 3
  | [] => .int 0
  | e::es => .add e (sumExpr es)
def mulCoeff (a b : ℕ → Expr 3) (n : ℕ) : Expr 3 :=
  sumExpr (List.ofFn (fun i : Fin (n+1) => .mul (a i.val) (b (n-i.val))))
def powCoeff (a : ℕ → Expr 3) : ℕ → ℕ → Expr 3
  | 0, j => if j=0 then .int 1 else .int 0
  | n+1, j => mulCoeff (powCoeff a n) a j

def coefficient : Expr 4 → ℕ → Expr 3
  | .int c,j => if j=0 then .int c else .int 0
  | .var i,j =>
      if i=3 then (if j=1 then .int 1 else .int 0)
      else if j=0 then .var ⟨i.val%3, Nat.mod_lt _ (by decide)⟩ else .int 0
  | .add a b,j => .add (coefficient a j) (coefficient b j)
  | .mul a b,j => mulCoeff (coefficient a) (coefficient b) j
  | .pow a n,j => powCoeff (coefficient a) n j

noncomputable def splitPolynomial {R : Type*} [CommRing R] (xs : Fin 3 → R)
    (e : Expr 4) : Polynomial R := eval ![Polynomial.C (xs 0),Polynomial.C (xs 1),
      Polynomial.C (xs 2),Polynomial.X] e

variable {R : Type*} [CommRing R]
theorem eval_sumExpr (xs : Fin 3 → R) (es : List (Expr 3)) :
    eval xs (sumExpr es)=(es.map (eval xs)).sum := by
  induction es with
  | nil => simp [sumExpr,eval]
  | cons e es ih => simp [sumExpr,eval,ih]

theorem eval_mulCoeff (xs : Fin 3 → R) (a b : ℕ → Expr 3) (n : ℕ) :
    eval xs (mulCoeff a b n)=∑ i : Fin (n+1),eval xs (a i.val)*eval xs (b (n-i.val)) := by
  rw [mulCoeff,eval_sumExpr,List.map_ofFn,List.sum_ofFn]
  rfl

theorem mulCoeff_sound (xs : Fin 3 → R) (a b : ℕ → Expr 3) (p q : Polynomial R)
    (ha : ∀ j,eval xs (a j)=p.coeff j) (hb : ∀ j,eval xs (b j)=q.coeff j) (n : ℕ) :
    eval xs (mulCoeff a b n)=(p*q).coeff n := by
  rw [eval_mulCoeff,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [ha,hb]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => p.coeff k*q.coeff (n-k)) (n+1)

theorem powCoeff_sound (xs : Fin 3 → R) (a : ℕ → Expr 3) (p : Polynomial R)
    (ha : ∀ j,eval xs (a j)=p.coeff j) (n j : ℕ) :
    eval xs (powCoeff a n j)=(p^n).coeff j := by
  induction n generalizing j with
  | zero => by_cases hj : j=0 <;> simp [powCoeff,eval,Polynomial.coeff_one,hj]
  | succ n ih =>
      rw [powCoeff,pow_succ]
      exact mulCoeff_sound xs (powCoeff a n) a (p^n) p ih ha j

theorem coefficient_sound (xs : Fin 3 → R) (e : Expr 4) (j : ℕ) :
    eval xs (coefficient e j)=(splitPolynomial xs e).coeff j := by
  induction e generalizing j with
  | int c =>
      change eval xs (if j=0 then .int c else .int 0)=((c : Polynomial R)).coeff j
      rw [←Polynomial.C_eq_intCast]
      rw [Polynomial.coeff_C]
      by_cases hj : j=0 <;> simp only [hj,if_true,if_false,eval,Int.cast_zero]
  | var i =>
      fin_cases i <;> by_cases hj0 : j=0 <;> by_cases hj1 : j=1 <;>
        simp [coefficient,splitPolynomial,eval,hj0,hj1,eq_comm]
      all_goals first | rw [Polynomial.coeff_C] | rw [Polynomial.coeff_X]
      all_goals simp_all [eq_comm]
  | add a b ha hb => simp [coefficient,splitPolynomial,eval,ha,hb]
  | mul a b ha hb =>
      exact mulCoeff_sound xs (coefficient a) (coefficient b)
        (splitPolynomial xs a) (splitPolynomial xs b) ha hb j
  | pow a n ha => exact powCoeff_sound xs (coefficient a) (splitPolynomial xs a) ha n j

theorem splitPolynomial_degree (xs : Fin 3 → R) (e : Expr 4) :
    (splitPolynomial xs e).natDegree≤degree e 3 := by
  induction e with
  | int c => simp [splitPolynomial,eval,degree]
  | var i =>
      fin_cases i <;> simp [splitPolynomial,eval,degree]
      exact Polynomial.natDegree_X_le
  | add a b ha hb =>
      exact Polynomial.natDegree_add_le_of_le ha hb
  | mul a b ha hb => exact Polynomial.natDegree_mul_le_of_le ha hb
  | pow a n ha => exact Polynomial.natDegree_pow_le_of_le n ha

theorem splitPolynomial_eval (xs : Fin 3 → R) (Y : R) (e : Expr 4) :
    (splitPolynomial xs e).eval Y=eval ![xs 0,xs 1,xs 2,Y] e := by
  induction e with
  | int c => simp [splitPolynomial,eval]
  | var i => fin_cases i <;> simp [splitPolynomial,eval]
  | add a b ha hb => simpa [splitPolynomial,eval] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simpa [splitPolynomial,eval] using congrArg₂ (·*·) ha hb
  | pow a n ha => simpa [splitPolynomial,eval] using congrArg (·^n) ha

theorem eq_zero_of_coefficients (xs : Fin 3 → R) (e : Expr 4)
    (hz : ∀ j≤degree e 3,eval xs (coefficient e j)=0) (Y : R) :
    eval ![xs 0,xs 1,xs 2,Y] e=0 := by
  have hp : splitPolynomial xs e=0 := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_zero]
    by_cases hj : j≤degree e 3
    · rw [←coefficient_sound];exact hz j hj
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((splitPolynomial_degree xs e).trans_lt (Nat.lt_of_not_ge hj))
  rw [←splitPolynomial_eval,hp]
  simp

#print axioms coefficient_sound
#print axioms eq_zero_of_coefficients
end JonesRec.Recon.PolynomialCircuitSplit
