import JonesRec.Recon.PolynomialCircuitConstant
namespace JonesRec.Recon.PolynomialCircuitSplitFast
open PolynomialCircuit PolynomialCircuitSplit PolynomialCircuitSplitSparse PolynomialCircuitConstant

def powFast (a : ℕ → Expr 3) (d : ℕ) : ℕ → ℕ → Expr 3
  | n,j => if j=0 then smartPow (a 0) n else
      match n with
      | 0 => .int 0
      | n+1 => if (n+1)*d<j then .int 0 else mulSmart (powFast a d n) a j

def fastCoefficient (e : Expr 4) (j : ℕ) : Expr 3 :=
  if j=0 then constant e else
  if degree e 3<j then .int 0 else
    match e with
    | .int c => if j=0 then .int c else .int 0
    | .var i =>
        if i=3 then (if j=1 then .int 1 else .int 0)
        else if j=0 then .var ⟨i.val%3,Nat.mod_lt _ (by decide)⟩ else .int 0
    | .add a b => smartAdd (fastCoefficient a j) (fastCoefficient b j)
    | .mul a b => mulSmart (fastCoefficient a) (fastCoefficient b) j
    | .pow a n => powFast (fastCoefficient a) (degree a 3) n j

variable {R : Type*} [CommRing R]
theorem powFast_sound (xs : Fin 3 → R) (a : ℕ → Expr 3) (p : Polynomial R)
    (d : ℕ) (hd : p.natDegree≤d) (ha : ∀ j,eval xs (a j)=p.coeff j) (n j : ℕ) :
    eval xs (powFast a d n j)=(p^n).coeff j := by
  induction n generalizing j with
  | zero =>
      by_cases hj : j=0 <;> simp [powFast,smartPow,eval,hj,Polynomial.coeff_one]
  | succ n ih =>
      by_cases hj0 : j=0
      · subst j
        rw [powFast,if_pos rfl,eval_smartPow,ha]
        simp [Polynomial.coeff_zero_eq_eval_zero]
      · rw [powFast,if_neg hj0]
        by_cases hj : (n+1)*d<j
        · rw [if_pos hj]
          simp only [eval,Int.cast_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Polynomial.natDegree_pow_le_of_le (n+1) hd).trans_lt hj)).symm
        · rw [if_neg hj,eval_mulSmart,pow_succ]
          exact mulCoeff_sound xs (powFast a d n) a (p^n) p ih ha j

theorem fastCoefficient_sound (xs : Fin 3 → R) (e : Expr 4) (j : ℕ) :
    eval xs (fastCoefficient e j)=(splitPolynomial xs e).coeff j := by
  induction e generalizing j with
  | int c =>
      by_cases hj0 : j=0
      · subst j
        rw [fastCoefficient,if_pos rfl]
        exact constant_coefficient xs _
      · rw [fastCoefficient,if_neg hj0]
        by_cases hj : degree (.int c : Expr 4) 3<j
        · rw [if_pos hj]
          simp only [eval,Int.cast_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt
            ((splitPolynomial_degree xs (.int c)).trans_lt hj)).symm
        · simpa only [if_neg hj,coefficient, hj0] using coefficient_sound xs (.int c) j
  | var i =>
      by_cases hj0 : j=0
      · subst j
        rw [fastCoefficient,if_pos rfl]
        exact constant_coefficient xs _
      · rw [fastCoefficient,if_neg hj0]
        by_cases hj : degree (.var i : Expr 4) 3<j
        · rw [if_pos hj]
          simp only [eval,Int.cast_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt
            ((splitPolynomial_degree xs (.var i)).trans_lt hj)).symm
        · simpa only [if_neg hj,coefficient, hj0] using coefficient_sound xs (.var i) j
  | add a b ha hb =>
      by_cases hj0 : j=0
      · subst j
        rw [fastCoefficient,if_pos rfl]
        exact constant_coefficient xs _
      · rw [fastCoefficient,if_neg hj0]
        by_cases hj : degree (.add a b) 3<j
        · rw [if_pos hj]
          simp only [eval,Int.cast_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt
            ((splitPolynomial_degree xs (.add a b)).trans_lt hj)).symm
        · rw [if_neg hj,eval_smartAdd,ha,hb]
          rfl
  | mul a b ha hb =>
      by_cases hj0 : j=0
      · subst j
        rw [fastCoefficient,if_pos rfl]
        exact constant_coefficient xs _
      · rw [fastCoefficient,if_neg hj0]
        by_cases hj : degree (.mul a b) 3<j
        · rw [if_pos hj]
          simp only [eval,Int.cast_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt
            ((splitPolynomial_degree xs (.mul a b)).trans_lt hj)).symm
        · rw [if_neg hj,eval_mulSmart]
          exact mulCoeff_sound xs (fastCoefficient a) (fastCoefficient b)
            (splitPolynomial xs a) (splitPolynomial xs b) ha hb j
  | pow a n ha =>
      by_cases hj0 : j=0
      · subst j
        rw [fastCoefficient,if_pos rfl]
        exact constant_coefficient xs _
      · rw [fastCoefficient,if_neg hj0]
        by_cases hj : degree (.pow a n) 3<j
        · rw [if_pos hj]
          simp only [eval,Int.cast_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt
            ((splitPolynomial_degree xs (.pow a n)).trans_lt hj)).symm
        · rw [if_neg hj]
          exact powFast_sound xs (fastCoefficient a) (splitPolynomial xs a)
            (degree a 3) (splitPolynomial_degree xs a) ha n j
  
  theorem eq_zero_of_sparse_coefficients (xs : Fin 3 → R) (e : Expr 4)
      (hz : ∀ j≤degree e 3,eval xs (fastCoefficient e j)=0) (Y : R) :
      eval ![xs 0,xs 1,xs 2,Y] e=0 := by
    apply eq_zero_of_coefficients xs e
    intro j hj
    rw [coefficient_sound,←fastCoefficient_sound]
    exact hz j hj
#print axioms fastCoefficient_sound
end JonesRec.Recon.PolynomialCircuitSplitFast
