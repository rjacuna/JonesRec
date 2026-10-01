import JonesRec.Ore.QShift

/-! Polynomial-coefficient Ore operators act on complete sequences.
All coefficient evaluations are total ring homomorphisms, including at
singular indices; no germ quotient or rational-function evaluation is used. -/
namespace JonesRec.Holonomic
open Multiplicative
variable (K : Type*) [Field K]

def QPolynomial (_q : K) : Type _ := Polynomial K
namespace QPolynomial
variable {K} (q : K)
noncomputable instance : CommRing (QPolynomial K q) := inferInstanceAs (CommRing (Polynomial K))
noncomputable instance : IsDomain (QPolynomial K q) := inferInstanceAs (IsDomain (Polynomial K))
noncomputable def ofPoly : Polynomial K ≃+* QPolynomial K q := RingEquiv.refl _
noncomputable def shiftAut : RingAut (QPolynomial K q) := by
  classical
  exact if hq : q = 0 then RingEquiv.refl _ else
    ((ofPoly q).symm.trans (JonesRec.Ore.polyShift K q hq)).trans (ofPoly q)
noncomputable instance : MulSemiringAction (Multiplicative ℕ) (QPolynomial K q) :=
  MulSemiringAction.compHom _ (powersHom (RingAut (QPolynomial K q)) (shiftAut q))
lemma smul_def (n : ℕ) (p : QPolynomial K q) :
    ofAdd n • p = (shiftAut q ^ n) p := rfl
lemma smul_one (hq : q ≠ 0) (p : Polynomial K) :
    ofAdd 1 • ofPoly q p = ofPoly q (p.comp (Polynomial.C q * Polynomial.X)) := by
  rw [smul_def, pow_one]
  simp only [shiftAut, dif_neg hq, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    JonesRec.Ore.polyShift_apply]

noncomputable def eval (p : QPolynomial K q) (n : ℕ) : K :=
  ((ofPoly q).symm p).eval (q ^ n)
lemma eval_ofPoly (p : Polynomial K) (n : ℕ) : eval q (ofPoly q p) n = p.eval (q^n) := rfl
lemma eval_smul_one (hq : q ≠ 0) (p : QPolynomial K q) (n : ℕ) :
    eval q (ofAdd 1 • p) n = eval q p (n+1) := by
  obtain ⟨p, rfl⟩ := (ofPoly q).surjective p
  rw [smul_one q hq]
  simp only [eval_ofPoly, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, pow_succ]
  rw [mul_comm q (q ^ n)]
lemma eval_smul (hq : q ≠ 0) (p : QPolynomial K q) (n k : ℕ) :
    eval q (ofAdd k • p) n = eval q p (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show ofAdd (k+1) = ofAdd 1 * ofAdd k by rw [← ofAdd_add, Nat.add_comm],
      mul_smul, eval_smul_one q hq, ih]
    congr 1
    omega
noncomputable def evalHom : QPolynomial K q →+* (ℕ → K) :=
  RingHom.pi (fun n => (Polynomial.evalRingHom (q^n)).comp (ofPoly q).symm.toRingHom)
end QPolynomial

namespace PolynomialOreAction
open QPolynomial SkewPolynomial
variable {K}
abbrev Op (q : K) := SkewPolynomial (QPolynomial K q)
noncomputable def shift : AddMonoid.End (ℕ → K) where
  toFun f n := f (n+1)
  map_zero' := rfl
  map_add' _ _ := rfl
lemma shift_pow (k : ℕ) (f : ℕ → K) (n : ℕ) :
    (shift ^ k : AddMonoid.End (ℕ → K)) f n = f (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (shift ^ k : AddMonoid.End (ℕ → K)) f (n+1) = _
    rw [ih]
    congr 1
    omega
noncomputable def mulEnd : (ℕ → K) →+* AddMonoid.End (ℕ → K) where
  toFun a := AddMonoidHom.mulLeft a
  map_one' := by ext f n; exact one_mul _
  map_mul' a b := by ext f n; exact mul_assoc _ _ _
  map_zero' := by ext f n; exact zero_mul _
  map_add' a b := by ext f n; exact add_mul _ _ _
noncomputable def act (q : K) (hq : q ≠ 0) : Op q →+* AddMonoid.End (ℕ → K) :=
  SkewMonoidAlgebra.liftNCRingHom (mulEnd.comp (QPolynomial.evalHom q))
    (powersHom _ shift) (fun {x y} => by
      ext f n
      rw [powersHom_apply]
      change QPolynomial.eval q (y • x) n * (shift ^ toAdd y) f n =
        (shift ^ toAdd y) ((QPolynomial.evalHom q x) * f) n
      rw [shift_pow, shift_pow]
      change QPolynomial.eval q (y • x) n * f (n+toAdd y) =
        QPolynomial.eval q x (n+toAdd y) * f (n+toAdd y)
      rw [← QPolynomial.eval_smul q hq, ofAdd_toAdd])

@[reducible] noncomputable def module (q : K) (hq : q ≠ 0) : Module (Op q) (ℕ → K) :=
  Module.compHom (ℕ → K) (act q hq)

theorem act_monomial (q : K) (hq : q ≠ 0) (k : ℕ) (p : QPolynomial K q)
    (f : ℕ → K) (n : ℕ) :
    act q hq (monomial k p) f n = QPolynomial.eval q p n * f (n+k) := by
  have h : act q hq (monomial k p) =
      mulEnd (QPolynomial.evalHom q p) * shift ^ k := by
    rw [SkewPolynomial.monomial_def]
    exact (SkewMonoidAlgebra.liftNC_single _ _ _ _).trans (by rw [powersHom_apply, toAdd_ofAdd]; rfl)
  rw [h]
  change QPolynomial.eval q p n * (shift ^ k) f n = _
  rw [shift_pow]

theorem act_mul (q : K) (hq : q ≠ 0) (P Q : Op q) (f : ℕ → K) :
    act q hq (P*Q) f = act q hq P (act q hq Q f) := by
  rw [map_mul]
  rfl

end PolynomialOreAction
end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.PolynomialOreAction.act_mul
