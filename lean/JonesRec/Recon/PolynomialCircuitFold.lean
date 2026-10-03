import JonesRec.Recon.PolynomialCircuit

/-! A small semantics-preserving circuit pass removes literal arithmetic and
unit products before packed arithmetic. It does not expand variable powers. -/
namespace JonesRec.Recon.PolynomialCircuitFold
open PolynomialCircuit

def addFold {d : ℕ} : Expr d → Expr d → Expr d
  | .int a, .int b => .int (a+b)
  | .int a, b => if a=0 then b else .add (.int a) b
  | a, .int b => if b=0 then a else .add a (.int b)
  | a,b => .add a b

def mulFold {d : ℕ} : Expr d → Expr d → Expr d
  | .int a, .int b => .int (a*b)
  | .int a, b => if a=0 then .int 0 else if a=1 then b else .mul (.int a) b
  | a, .int b => if b=0 then .int 0 else if b=1 then a else .mul a (.int b)
  | a,b => .mul a b

def powFold {d : ℕ} (a : Expr d) (n : ℕ) : Expr d :=
  if n=0 then .int 1 else if n=1 then a else
    match a with
    | .int c => if c=0 then .int 0 else if c=1 then .int 1 else .pow a n
    | _ => .pow a n

def fold {d : ℕ} : Expr d → Expr d
  | .int c => .int c
  | .var i => .var i
  | .add a b => addFold (fold a) (fold b)
  | .mul a b => mulFold (fold a) (fold b)
  | .pow a n => powFold (fold a) n

variable {R : Type*} [CommRing R]
theorem eval_addFold {d : ℕ} (xs : Fin d → R) (a b : Expr d) :
    eval xs (addFold a b)=eval xs a+eval xs b := by
  cases a <;> cases b <;> simp [addFold,eval]
  all_goals split_ifs <;> simp_all [eval]

theorem eval_mulFold {d : ℕ} (xs : Fin d → R) (a b : Expr d) :
    eval xs (mulFold a b)=eval xs a*eval xs b := by
  cases a <;> cases b <;> simp [mulFold,eval]
  all_goals split_ifs <;> simp_all [eval]

theorem eval_powFold {d : ℕ} (xs : Fin d → R) (a : Expr d) (n : ℕ) :
    eval xs (powFold a n)=(eval xs a)^n := by
  by_cases h0 : n=0
  · simp [powFold,h0,eval]
  by_cases h1 : n=1
  · simp [powFold,h0,h1,eval]
  cases a <;> simp [powFold,h0,h1,eval]
  split_ifs <;> simp_all [eval]

theorem eval_fold {d : ℕ} (xs : Fin d → R) (a : Expr d) :
    eval xs (fold a)=eval xs a := by
  induction a with
  | int c => rfl
  | var i => rfl
  | add a b ha hb => simp only [fold,eval_addFold,ha,hb,eval]
  | mul a b ha hb => simp only [fold,eval_mulFold,ha,hb,eval]
  | pow a n ha => simp only [fold,eval_powFold,ha,eval]

#print axioms eval_fold
end JonesRec.Recon.PolynomialCircuitFold
