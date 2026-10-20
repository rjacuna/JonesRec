import JonesRec.SkeinUV.Halving

/-! The quadratic-to-affine guard and twist scalar in generic.py:twist.
The three quadratic coefficients must vanish before division by two. These
lemmas prove the accepted scalar formula, not a topological crossing identity.
-/
namespace JonesRec.SkeinUV.Twist

structure Quadratic where
  a2 : ℤ
  b2 : ℤ
  ab : ℤ
  a1 : ℤ
  b1 : ℤ
  c0 : ℤ

def square (l : Label) : Quadratic :=
  ⟨l.a*l.a,l.b*l.b,2*l.a*l.b,2*l.a*l.c+2*l.a,
    2*l.b*l.c+2*l.b,l.c*l.c+2*l.c⟩

def sub (q r : Quadratic) : Quadratic :=
  ⟨q.a2-r.a2,q.b2-r.b2,q.ab-r.ab,q.a1-r.a1,q.b1-r.b1,q.c0-r.c0⟩

def evaluate (q : Quadratic) (a b : ℤ) : ℤ :=
  q.a2*a*a+q.b2*b*b+q.ab*a*b+q.a1*a+q.b1*b+q.c0

def affine (q : Quadratic) : Label := ⟨q.a1,q.b1,q.c0⟩
def AffineAccepted (q : Quadratic) : Prop := q.a2=0 ∧ q.b2=0 ∧ q.ab=0

theorem square_evaluate (l : Label) (a b : ℤ) :
    evaluate (square l) a b = l.evaluate a b * (l.evaluate a b+2) := by
  simp only [evaluate,square,Label.evaluate]
  ring

theorem sub_evaluate (q r : Quadratic) (a b : ℤ) :
    evaluate (sub q r) a b = evaluate q a b - evaluate r a b := by
  simp only [evaluate,sub]
  ring

theorem affine_evaluate (q : Quadratic) (h : AffineAccepted q) (a b : ℤ) :
    (affine q).evaluate a b = evaluate q a b := by
  rcases h with ⟨ha,hb,hab⟩
  simp [affine,Label.evaluate,evaluate,ha,hb,hab]

def delta (x y z : Label) : Quadratic := sub (sub (square z) (square x)) (square y)

theorem exponent_correct (x y z : Label)
    (h : AffineAccepted (delta x y z)) (he : (affine (delta x y z)).AllEven)
    (a b : ℤ) :
    (affine (delta x y z)).half.evaluate a b =
      (z.evaluate a b*(z.evaluate a b+2) - x.evaluate a b*(x.evaluate a b+2) -
        y.evaluate a b*(y.evaluate a b+2))/2 := by
  rw [Label.half_evaluate _ he]
  apply congrArg (fun n : ℤ => n/2)
  rw [affine_evaluate _ h]
  simp only [delta,sub_evaluate,square_evaluate]

variable {K : Type*} [Field K]

def scalar (A : Kˣ) (parity exponent : ℤ) : K :=
  (-1 : K)^parity * (A : K)^exponent

theorem scalar_reverse (A : Kˣ) (parity exponent : ℤ) :
    scalar A parity exponent * scalar A parity (-exponent) = 1 := by
  have hs : (-1 : K)^parity * (-1 : K)^parity = 1 := by
    rw [← mul_zpow]
    simp
  have ha : (A : K)^exponent ≠ 0 := zpow_ne_zero _ (Units.ne_zero A)
  calc
    scalar A parity exponent * scalar A parity (-exponent) =
        ((-1 : K)^parity * (-1 : K)^parity) *
          ((A : K)^exponent * (A : K)^(-exponent)) := by unfold scalar; ring
    _ = 1 := by rw [hs,zpow_neg,mul_inv_cancel₀ ha,one_mul]

end JonesRec.SkeinUV.Twist
#print axioms JonesRec.SkeinUV.Twist.exponent_correct
#print axioms JonesRec.SkeinUV.Twist.scalar_reverse
