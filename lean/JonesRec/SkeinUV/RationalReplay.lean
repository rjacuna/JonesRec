import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact sparse Laurent arithmetic replay. Fractions are related by exact polynomial cross multiplication. The wire
checker and its expression certificates are defined in downstream modules. -/
namespace JonesRec.SkeinUV.RationalReplay
noncomputable section
abbrev Key := ℤ × ℤ × ℤ
abbrev Poly := AddMonoidAlgebra ℚ Key

structure Fraction where
  numerator : Poly
  denominator : Poly
  deriving DecidableEq

def Fraction.one : Fraction := ⟨1,1⟩
def Fraction.constant (q : ℚ) : Fraction := ⟨AddMonoidAlgebra.single 0 q,1⟩
def Fraction.monomial (k : Key) : Fraction := ⟨AddMonoidAlgebra.single k 1,1⟩
def Fraction.add (p q : Fraction) : Fraction :=
  ⟨p.numerator*q.denominator+q.numerator*p.denominator,p.denominator*q.denominator⟩
def Fraction.mul (p q : Fraction) : Fraction :=
  ⟨p.numerator*q.numerator,p.denominator*q.denominator⟩
def Fraction.inv (p : Fraction) : Fraction := ⟨p.denominator,p.numerator⟩
def Fraction.neg (p : Fraction) : Fraction := ⟨-p.numerator,p.denominator⟩
def Fraction.equivalent (p q : Fraction) : Prop :=
  p.numerator*q.denominator=q.numerator*p.denominator

instance (p q : Fraction) : Decidable (p.equivalent q) :=
  inferInstanceAs (Decidable (p.numerator*q.denominator=q.numerator*p.denominator))

variable {K : Type*} [Field K]

def powers (A u v : Kˣ) : Multiplicative Key →* K where
  toFun k := ((A^(Multiplicative.toAdd k).1:Kˣ):K) *
    ((u^(Multiplicative.toAdd k).2.1:Kˣ):K) * ((v^(Multiplicative.toAdd k).2.2:Kˣ):K)
  map_one' := by simp
  map_mul' x y := by
    change ((A^((Multiplicative.toAdd x).1+(Multiplicative.toAdd y).1):Kˣ):K) *
      ((u^((Multiplicative.toAdd x).2.1+(Multiplicative.toAdd y).2.1):Kˣ):K) *
      ((v^((Multiplicative.toAdd x).2.2+(Multiplicative.toAdd y).2.2):Kˣ):K) = _
    simp only [zpow_add,Units.val_mul]
    ring

def evalPoly (f : ℚ →+* K) (A u v : Kˣ) : Poly →+* K :=
  AddMonoidAlgebra.liftNCRingHom f (powers A u v) (fun _ _ => Commute.all _ _)

def Fraction.eval (p : Fraction) (f : Poly →+* K) : K := f p.numerator/f p.denominator

def Fraction.regular (p : Fraction) (f : Poly →+* K) : Prop := f p.denominator≠0

theorem equivalent_eval (p q : Fraction) (f : Poly →+* K)
    (h : p.equivalent q) (hp : p.regular f) (hq : q.regular f) : p.eval f=q.eval f := by
  apply (div_eq_div_iff hp hq).mpr
  simpa only [map_mul] using congrArg f h

theorem eval_add (p q : Fraction) (f : Poly →+* K) (hp : p.regular f) (hq : q.regular f) :
    (p.add q).eval f=p.eval f+q.eval f := by
  simp only [Fraction.eval,Fraction.add,map_add,map_mul]
  simpa only [mul_comm] using (div_add_div (f p.numerator) (f q.numerator) hp hq).symm

theorem eval_mul (p q : Fraction) (f : Poly →+* K) :
    (p.mul q).eval f=p.eval f*q.eval f := by
  simp only [Fraction.eval,Fraction.mul,map_mul,div_mul_div_comm]

theorem eval_inv (p : Fraction) (f : Poly →+* K) :
    p.inv.eval f=(p.eval f)⁻¹ := by simp [Fraction.eval,Fraction.inv,inv_div]

theorem eval_neg (p : Fraction) (f : Poly →+* K) :
    p.neg.eval f= -p.eval f := by simp only [Fraction.eval,Fraction.neg,map_neg,neg_div]

end
end JonesRec.SkeinUV.RationalReplay
#print axioms JonesRec.SkeinUV.RationalReplay.equivalent_eval
