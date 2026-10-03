import JonesRec.Recon.PolynomialCircuitSplitFast

namespace JonesRec.Recon.PolynomialCircuitRename
open PolynomialCircuit

def rename {d e : ℕ} (f : Fin d → Fin e) : Expr d → Expr e
  | .int c => .int c
  | .var i => .var (f i)
  | .add a b => .add (rename f a) (rename f b)
  | .mul a b => .mul (rename f a) (rename f b)
  | .pow a n => .pow (rename f a) n

variable {R : Type*} [CommRing R]
theorem eval_rename {d e : ℕ} (f : Fin d → Fin e) (xs : Fin e → R) (a : Expr d) :
    eval xs (rename f a)=eval (xs ∘ f) a := by
  induction a with
  | int c => rfl
  | var i => rfl
  | add a b ha hb => simp only [rename,eval,ha,hb]
  | mul a b ha hb => simp only [rename,eval,ha,hb]
  | pow a n ha => simp only [rename,eval,ha]

def thirdToLast : Fin 3 → Fin 4 := ![0,1,3]

theorem eval_thirdToLast (v N Z : R) (a : Expr 3) :
    eval ![v,N,0,Z] (rename thirdToLast a)=eval ![v,N,Z] a := by
  rw [eval_rename]
  congr 1
  funext i
  fin_cases i <;> rfl

#print axioms eval_thirdToLast
end JonesRec.Recon.PolynomialCircuitRename
