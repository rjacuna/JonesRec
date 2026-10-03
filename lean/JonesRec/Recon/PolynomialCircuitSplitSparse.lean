import JonesRec.Recon.PolynomialCircuitSplit

/-! Degree-pruned extraction avoids expanding coefficients known to vanish,
including powers of expressions independent of the inner variable. -/
namespace JonesRec.Recon.PolynomialCircuitSplitSparse
open PolynomialCircuit PolynomialCircuitSplit

def isZero : Expr 3 → Bool
  | .int c => c==0
  | _ => false
def smartAdd (a b : Expr 3) : Expr 3 :=
  if isZero a then b else if isZero b then a else .add a b
def smartMul (a b : Expr 3) : Expr 3 :=
  if isZero a || isZero b then .int 0 else .mul a b
def sumSmart : List (Expr 3) → Expr 3
  | [] => .int 0
  | e::es => smartAdd e (sumSmart es)
def mulSmart (a b : ℕ → Expr 3) (n : ℕ) : Expr 3 :=
  sumSmart (List.ofFn (fun i : Fin (n+1) => smartMul (a i.val) (b (n-i.val))))
def powSmart (a : ℕ → Expr 3) (d : ℕ) : ℕ → ℕ → Expr 3
  | 0,j => if j=0 then .int 1 else .int 0
  | n+1,j => if (n+1)*d<j then .int 0 else mulSmart (powSmart a d n) a j

def sparseCoefficient (e : Expr 4) (j : ℕ) : Expr 3 :=
  if degree e 3<j then .int 0 else
    match e with
    | .int c => if j=0 then .int c else .int 0
    | .var i =>
        if i=3 then (if j=1 then .int 1 else .int 0)
        else if j=0 then .var ⟨i.val%3,Nat.mod_lt _ (by decide)⟩ else .int 0
    | .add a b => smartAdd (sparseCoefficient a j) (sparseCoefficient b j)
    | .mul a b => mulSmart (sparseCoefficient a) (sparseCoefficient b) j
    | .pow a n => powSmart (sparseCoefficient a) (degree a 3) n j

variable {R : Type*} [CommRing R]
theorem eval_smartAdd (xs : Fin 3 → R) (a b : Expr 3) :
    eval xs (smartAdd a b)=eval xs a+eval xs b := by
  cases a <;> cases b <;> simp [smartAdd,isZero,eval]
  all_goals split_ifs <;> simp_all [eval]
theorem eval_smartMul (xs : Fin 3 → R) (a b : Expr 3) :
    eval xs (smartMul a b)=eval xs a*eval xs b := by
  cases a <;> cases b <;> simp [smartMul,isZero,eval]
  all_goals split_ifs <;> simp_all [eval]
  all_goals aesop
theorem eval_sumSmart (xs : Fin 3 → R) (es : List (Expr 3)) :
    eval xs (sumSmart es)=(es.map (eval xs)).sum := by
  induction es with
  | nil => simp [sumSmart,eval]
  | cons e es ih => simp [sumSmart,eval_smartAdd,ih]
theorem eval_mulSmart (xs : Fin 3 → R) (a b : ℕ → Expr 3) (n : ℕ) :
    eval xs (mulSmart a b n)=eval xs (mulCoeff a b n) := by
  rw [mulSmart,eval_sumSmart,List.map_ofFn,List.sum_ofFn,eval_mulCoeff]
  simp only [Function.comp_def,eval_smartMul]

theorem powSmart_sound (xs : Fin 3 → R) (a : ℕ → Expr 3) (p : Polynomial R)
    (d : ℕ) (hd : p.natDegree≤d) (ha : ∀ j,eval xs (a j)=p.coeff j) (n j : ℕ) :
    eval xs (powSmart a d n j)=(p^n).coeff j := by
  induction n generalizing j with
  | zero => by_cases hj : j=0 <;> simp [powSmart,eval,Polynomial.coeff_one,hj]
  | succ n ih =>
      by_cases hj : (n+1)*d<j
      · rw [powSmart,if_pos hj]
        simp only [eval,Int.cast_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_pow_le_of_le (n+1) hd).trans_lt hj)).symm
      · rw [powSmart,if_neg hj,eval_mulSmart,pow_succ]
        exact mulCoeff_sound xs (powSmart a d n) a (p^n) p ih ha j

theorem sparseCoefficient_sound (xs : Fin 3 → R) (e : Expr 4) (j : ℕ) :
    eval xs (sparseCoefficient e j)=(splitPolynomial xs e).coeff j := by
  induction e generalizing j with
  | int c =>
      by_cases hj : degree (.int c : Expr 4) 3<j
      · rw [sparseCoefficient,if_pos hj]
        simp only [eval,Int.cast_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((splitPolynomial_degree xs (.int c)).trans_lt hj)).symm
      · simpa only [sparseCoefficient,if_neg hj,coefficient] using coefficient_sound xs (.int c) j
  | var i =>
      by_cases hj : degree (.var i : Expr 4) 3<j
      · rw [sparseCoefficient,if_pos hj]
        simp only [eval,Int.cast_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((splitPolynomial_degree xs (.var i)).trans_lt hj)).symm
      · simpa only [sparseCoefficient,if_neg hj,coefficient] using coefficient_sound xs (.var i) j
  | add a b ha hb =>
      by_cases hj : degree (.add a b) 3<j
      · rw [sparseCoefficient,if_pos hj]
        simp only [eval,Int.cast_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((splitPolynomial_degree xs (.add a b)).trans_lt hj)).symm
      · rw [sparseCoefficient,if_neg hj,eval_smartAdd,ha,hb]
        rfl
  | mul a b ha hb =>
      by_cases hj : degree (.mul a b) 3<j
      · rw [sparseCoefficient,if_pos hj]
        simp only [eval,Int.cast_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((splitPolynomial_degree xs (.mul a b)).trans_lt hj)).symm
      · rw [sparseCoefficient,if_neg hj,eval_mulSmart]
        exact mulCoeff_sound xs (sparseCoefficient a) (sparseCoefficient b)
          (splitPolynomial xs a) (splitPolynomial xs b) ha hb j
  | pow a n ha =>
      by_cases hj : degree (.pow a n) 3<j
      · rw [sparseCoefficient,if_pos hj]
        simp only [eval,Int.cast_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((splitPolynomial_degree xs (.pow a n)).trans_lt hj)).symm
      · rw [sparseCoefficient,if_neg hj]
        exact powSmart_sound xs (sparseCoefficient a) (splitPolynomial xs a)
          (degree a 3) (splitPolynomial_degree xs a) ha n j

theorem eq_zero_of_sparse_coefficients (xs : Fin 3 → R) (e : Expr 4)
    (hz : ∀ j≤degree e 3,eval xs (sparseCoefficient e j)=0) (Y : R) :
    eval ![xs 0,xs 1,xs 2,Y] e=0 := by
  apply eq_zero_of_coefficients xs e
  intro j hj
  rw [coefficient_sound,←sparseCoefficient_sound]
  exact hz j hj

#print axioms sparseCoefficient_sound
#print axioms eq_zero_of_sparse_coefficients
end JonesRec.Recon.PolynomialCircuitSplitSparse
