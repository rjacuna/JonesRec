import JonesRec.Recon.PolynomialCircuitConstant
import JonesRec.Recon.RationalCircuit
namespace JonesRec.Recon.RationalCircuitConstant
open PolynomialCircuitSplit PolynomialCircuitSplitSparse PolynomialCircuitConstant

def fraction : RationalCircuit.Expr 4 → PolynomialCircuit.Expr 3 × PolynomialCircuit.Expr 3
  | .int c => (.int c,.int 1)
  | .var i => (constant (.var i),.int 1)
  | .add a b =>
      let x:=fraction a; let y:=fraction b
      (smartAdd (smartMul x.1 y.2) (smartMul y.1 x.2),smartMul x.2 y.2)
  | .mul a b =>
      let x:=fraction a; let y:=fraction b
      (smartMul x.1 y.1,smartMul x.2 y.2)
  | .inv a => let x:=fraction a; (x.2,x.1)
  | .pow a n => let x:=fraction a; (smartPow x.1 n,smartPow x.2 n)

def cross (a b : RationalCircuit.Expr 4) : PolynomialCircuit.Expr 3 :=
  smartAdd (smartMul (fraction a).1 (fraction b).2)
    (smartMul (.int (-1)) (smartMul (fraction b).1 (fraction a).2))

variable {R : Type*} [CommRing R]
theorem fraction_sound (xs : Fin 3 → R) (e : RationalCircuit.Expr 4) :
    PolynomialCircuit.eval xs (fraction e).1=
      PolynomialCircuit.eval ![xs 0,xs 1,xs 2,0] (RationalCircuit.fraction e).1 ∧
    PolynomialCircuit.eval xs (fraction e).2=
      PolynomialCircuit.eval ![xs 0,xs 1,xs 2,0] (RationalCircuit.fraction e).2 := by
  induction e with
  | int c => simp [fraction,RationalCircuit.fraction,PolynomialCircuit.eval]
  | var i => simp only [fraction,RationalCircuit.fraction,constant_sound]
             simp [PolynomialCircuit.eval]
  | add a b ha hb => simp [fraction,RationalCircuit.fraction,eval_smartAdd,eval_smartMul,PolynomialCircuit.eval,ha,hb]
  | mul a b ha hb => simp [fraction,RationalCircuit.fraction,eval_smartMul,PolynomialCircuit.eval,ha,hb]
  | inv a ha => exact ⟨ha.2,ha.1⟩
  | pow a n ha => simp [fraction,RationalCircuit.fraction,eval_smartPow,PolynomialCircuit.eval,ha]

theorem cross_coefficient (xs : Fin 3 → R) (a b : RationalCircuit.Expr 4) :
    PolynomialCircuit.eval xs (cross a b)=
      (splitPolynomial xs (RationalCircuit.cross a b)).coeff 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,splitPolynomial_eval]
  simp [cross,RationalCircuit.cross,eval_smartAdd,eval_smartMul,PolynomialCircuit.eval,
    (fraction_sound xs a).1,(fraction_sound xs a).2,
    (fraction_sound xs b).1,(fraction_sound xs b).2]
#print axioms cross_coefficient
end JonesRec.Recon.RationalCircuitConstant
