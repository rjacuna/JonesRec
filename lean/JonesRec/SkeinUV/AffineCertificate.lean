import JonesRec.SkeinUV.SparseLaurent
import JonesRec.SkeinUV.AffineExpression
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! Exact certificates for exported affine arithmetic. Each intermediate value
is independently checked by sparse polynomial cross multiplication. -/
namespace JonesRec.SkeinUV.RationalReplay
namespace Wire

def Fraction.constant (q : ℚ) : Fraction := ⟨[(0,q)],[(0,1)]⟩
def Fraction.monomial (k : Key) : Fraction := ⟨[(k,1)],[(0,1)]⟩
def Fraction.add (p q : Fraction) : Fraction :=
  ⟨Wire.mul p.numerator q.denominator ++ Wire.mul q.numerator p.denominator,
   Wire.mul p.denominator q.denominator⟩
def Fraction.mul (p q : Fraction) : Fraction :=
  ⟨Wire.mul p.numerator q.numerator,Wire.mul p.denominator q.denominator⟩
def Fraction.inv (p : Fraction) : Fraction := ⟨p.denominator,p.numerator⟩
def Fraction.neg (p : Fraction) : Fraction := (Fraction.constant (-1)).mul p
def Fraction.pow (p : Fraction) : ℕ → Fraction
  | 0 => Fraction.constant 1
  | n+1 => p.mul (p.pow n)

theorem decode_constant (q : ℚ) : (Fraction.constant q).decode=.constant q := by
  simp [Fraction.constant,Fraction.decode,polynomial,RationalReplay.Fraction.constant,← AddMonoidAlgebra.one_def]
theorem decode_monomial (k : Key) : (Fraction.monomial k).decode=.monomial k := by
  simp [Fraction.monomial,Fraction.decode,polynomial,RationalReplay.Fraction.monomial,← AddMonoidAlgebra.one_def]
theorem decode_add (p q : Fraction) : (p.add q).decode=p.decode.add q.decode := by
  simp [Fraction.add,Fraction.decode,polynomial_append,polynomial_mul,RationalReplay.Fraction.add]
theorem decode_mul (p q : Fraction) : (p.mul q).decode=p.decode.mul q.decode := by
  simp [Fraction.mul,Fraction.decode,polynomial_mul,RationalReplay.Fraction.mul]
theorem decode_inv (p : Fraction) : p.inv.decode=p.decode.inv := rfl

inductive Certificate where
  | constant (q : ℚ) (reported : Fraction)
  | monomial (k : Key) (reported : Fraction)
  | add (x y : Certificate) (reported : Fraction)
  | mul (x y : Certificate) (reported : Fraction)
  | inv (x : Certificate) (reported : Fraction)
  deriving DecidableEq

def Certificate.expression : Certificate → Expr
  | .constant q _ => .constant q
  | .monomial k _ => .monomial k
  | .add x y _ => .add x.expression y.expression
  | .mul x y _ => .mul x.expression y.expression
  | .inv x _ => .inv x.expression

def Certificate.report : Certificate → Fraction
  | .constant _ p | .monomial _ p | .add _ _ p | .mul _ _ p | .inv _ p => p

def Certificate.expected : Certificate → Fraction
  | .constant q _ => .constant q
  | .monomial k _ => .monomial k
  | .add x y _ => x.report.add y.report
  | .mul x y _ => x.report.mul y.report
  | .inv x _ => x.report.inv

def Certificate.localCheck (c : Certificate) : Bool :=
  !(equal c.report.denominator []) && !(equal c.expected.denominator []) &&
    c.report.equivalent c.expected

def Certificate.check (c : Certificate) : Bool :=
  c.localCheck && match c with
    | .constant .. | .monomial .. => true
    | .add x y _ | .mul x y _ => x.check && y.check
    | .inv x _ => x.check

theorem Certificate.check_constant (q : ℚ) (p : Fraction)
    (h : (Certificate.constant q p).localCheck=true) : (Certificate.constant q p).check=true := by
  change (_ && true)=true
  simpa only [Bool.and_true] using h

theorem Certificate.check_monomial (k : Key) (p : Fraction)
    (h : (Certificate.monomial k p).localCheck=true) : (Certificate.monomial k p).check=true := by
  change (_ && true)=true
  simpa only [Bool.and_true] using h

theorem Certificate.check_add (x y : Certificate) (p : Fraction)
    (hx : x.check=true) (hy : y.check=true) (h : (Certificate.add x y p).localCheck=true) :
    (Certificate.add x y p).check=true := by
  change (_ && (x.check && y.check))=true
  simpa only [hx,hy,Bool.and_true] using h

theorem Certificate.check_mul (x y : Certificate) (p : Fraction)
    (hx : x.check=true) (hy : y.check=true) (h : (Certificate.mul x y p).localCheck=true) :
    (Certificate.mul x y p).check=true := by
  change (_ && (x.check && y.check))=true
  simpa only [hx,hy,Bool.and_true] using h

theorem Certificate.check_inv (x : Certificate) (p : Fraction)
    (hx : x.check=true) (h : (Certificate.inv x p).localCheck=true) :
    (Certificate.inv x p).check=true := by
  change (_ && x.check)=true
  simpa only [hx,Bool.and_true] using h

/-- Normalize negation and natural powers to the small arithmetic instruction
set, preserving the exact parenthesization used by the exporter. -/
def expand : Expr → Expr
  | .constant q => .constant q
  | .monomial k => .monomial k
  | .add x y => .add (expand x) (expand y)
  | .mul x y => .mul (expand x) (expand y)
  | .inv x => .inv (expand x)
  | .neg x => .mul (.constant (-1)) (expand x)
  | .pow x n => (List.replicate n (expand x)).foldr Expr.mul (.constant 1)

variable {K : Type*} [Field K]

noncomputable def Certificate.RegularAt (f : Poly →+* K) (c : Certificate) : Prop :=
  c.report.decode.regular f ∧ c.expected.decode.regular f ∧ match c with
    | .constant .. | .monomial .. => True
    | .add x y _ | .mul x y _ => x.RegularAt f ∧ y.RegularAt f
    | .inv x _ => x.RegularAt f

/-- The exporter can enumerate every specialization pole without supplying
any semantic equalities. Duplicate denominators are harmless. -/
def Certificate.denominators (c : Certificate) : List Polynomial :=
  [c.report.denominator,c.expected.denominator] ++ match c with
    | .constant .. | .monomial .. => []
    | .add x y _ | .mul x y _ => x.denominators ++ y.denominators
    | .inv x _ => x.denominators

theorem Certificate.regular_iff_denominators (c : Certificate) (f : Poly →+* K) :
    c.RegularAt f ↔ ∀ p ∈ c.denominators, f (polynomial p)≠0 := by
  induction c <;> simp_all [Certificate.RegularAt,Certificate.denominators,
    Fraction.decode,RationalReplay.Fraction.regular,or_imp,forall_and]

/-- Over a faithful formal Laurent-polynomial embedding, acceptance itself
supplies every denominator guard. Specialization can lose injectivity. -/
theorem Certificate.local_regular (c : Certificate) (f : Poly →+* K)
    (hf : Function.Injective f) (hc : c.localCheck=true) :
    c.report.decode.regular f ∧ c.expected.decode.regular f := by
  have hn (p : Polynomial) (hp : equal p [] ≠ true) : f (polynomial p)≠0 := by
    intro hz
    apply hp
    apply (equal_iff p []).mpr
    have hzero : polynomial p=0 := hf (by simpa only [map_zero] using hz)
    simpa only [polynomial] using hzero
  constructor
  · apply hn
    intro he
    simp [Certificate.localCheck,he] at hc
  · apply hn
    intro he
    simp [Certificate.localCheck,he] at hc

theorem Certificate.check_regular (c : Certificate) (f : Poly →+* K)
    (hf : Function.Injective f) (hc : c.check=true) : c.RegularAt f := by
  induction c with
  | constant q p =>
    change (_ && true)=true at hc
    exact ⟨(Certificate.local_regular _ f hf (Bool.and_eq_true_iff.mp hc).1).1,
      (Certificate.local_regular _ f hf (Bool.and_eq_true_iff.mp hc).1).2,trivial⟩
  | monomial k p =>
    change (_ && true)=true at hc
    exact ⟨(Certificate.local_regular _ f hf (Bool.and_eq_true_iff.mp hc).1).1,
      (Certificate.local_regular _ f hf (Bool.and_eq_true_iff.mp hc).1).2,trivial⟩
  | add x y p ix iy =>
    change (_ && (_ && _))=true at hc
    obtain ⟨hl,hxy⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
    exact ⟨(Certificate.local_regular _ f hf hl).1,(Certificate.local_regular _ f hf hl).2,ix hx,iy hy⟩
  | mul x y p ix iy =>
    change (_ && (_ && _))=true at hc
    obtain ⟨hl,hxy⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
    exact ⟨(Certificate.local_regular _ f hf hl).1,(Certificate.local_regular _ f hf hl).2,ix hx,iy hy⟩
  | inv x p ix =>
    change (_ && _)=true at hc
    obtain ⟨hl,hx⟩ := Bool.and_eq_true_iff.mp hc
    exact ⟨(Certificate.local_regular _ f hf hl).1,(Certificate.local_regular _ f hf hl).2,ix hx⟩

theorem Certificate.regular_report (c : Certificate) (f : Poly →+* K)
    (hr : c.RegularAt f) : c.report.decode.regular f := by
  cases c <;> exact hr.1

theorem Certificate.regular_expected (c : Certificate) (f : Poly →+* K)
    (hr : c.RegularAt f) : c.expected.decode.regular f := by
  cases c <;> exact hr.2.1

theorem Certificate.local_sound (c : Certificate) (f : Poly →+* K)
    (hc : c.localCheck=true) (hr : c.RegularAt f) :
    c.report.decode.eval f=c.expected.decode.eval f := by
  change ((_ && _) && _)=true at hc
  have he : c.report.equivalent c.expected=true := (Bool.and_eq_true_iff.mp hc).2
  exact equivalent_eval _ _ f ((Fraction.equivalent_iff _ _).mp he) (c.regular_report f hr) (c.regular_expected f hr)

theorem Certificate.sound (c : Certificate) (f : Poly →+* K)
    (hc : c.check=true) (hr : c.RegularAt f) :
    c.report.decode.eval f=c.expression.eval f := by
  induction c with
  | constant q p =>
    change (_ && true)=true at hc
    rw [Certificate.local_sound _ f (Bool.and_eq_true_iff.mp hc).1 hr]
    simp [Certificate.expected,decode_constant,RationalReplay.Fraction.eval,
      RationalReplay.Fraction.constant,Certificate.expression,Expr.eval]
  | monomial k p =>
    change (_ && true)=true at hc
    rw [Certificate.local_sound _ f (Bool.and_eq_true_iff.mp hc).1 hr]
    simp [Certificate.expected,decode_monomial,RationalReplay.Fraction.eval,
      RationalReplay.Fraction.monomial,Certificate.expression,Expr.eval]
  | add x y p ix iy =>
    change _ ∧ _ ∧ _ at hr
    change (_ && (_ && _))=true at hc
    obtain ⟨hl,hxy⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
    rw [Certificate.local_sound _ f hl hr]
    change (x.report.add y.report).decode.eval f = x.expression.eval f+y.expression.eval f
    rw [decode_add,eval_add _ _ f (x.regular_report f hr.2.2.1) (y.regular_report f hr.2.2.2),
      ix hx hr.2.2.1,iy hy hr.2.2.2]
  | mul x y p ix iy =>
    change _ ∧ _ ∧ _ at hr
    change (_ && (_ && _))=true at hc
    obtain ⟨hl,hxy⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
    rw [Certificate.local_sound _ f hl hr]
    change (x.report.mul y.report).decode.eval f = x.expression.eval f*y.expression.eval f
    rw [decode_mul,eval_mul,ix hx hr.2.2.1,iy hy hr.2.2.2]
  | inv x p ix =>
    change _ ∧ _ ∧ _ at hr
    change (_ && _)=true at hc
    obtain ⟨hl,hx⟩ := Bool.and_eq_true_iff.mp hc
    rw [Certificate.local_sound _ f hl hr]
    change x.report.inv.decode.eval f = (x.expression.eval f)⁻¹
    rw [decode_inv,eval_inv,ix hx hr.2.2]

theorem eval_expand (e : Expr) (f : Poly →+* K) : (expand e).eval f=e.eval f := by
  induction e with
  | constant q => rfl
  | monomial k => rfl
  | add x y ix iy => simp [expand,Expr.eval,ix,iy]
  | mul x y ix iy => simp [expand,Expr.eval,ix,iy]
  | inv x ix => simp [expand,Expr.eval,ix]
  | neg x ix => simp [expand,Expr.eval,ix,map_neg,AddMonoidAlgebra.single_neg,← AddMonoidAlgebra.one_def]
  | pow x n ix =>
    simp only [expand,Expr.eval]
    induction n with
    | zero => simp [Expr.eval,← AddMonoidAlgebra.one_def]
    | succ n ih => simp [List.replicate_succ,Expr.eval,ix,ih,pow_succ,mul_comm]

/-- The expected formula comes from the source metadata, not the reported
fraction. The only specialization assumptions are explicit denominator guards. -/
def Certificate.checkAgainst (c : Certificate) (e : Expr) : Bool :=
  c.check && decide (c.expression=expand e)

theorem Certificate.checked_expression (c : Certificate) (e : Expr) (f : Poly →+* K)
    (hc : c.checkAgainst e=true) (hr : c.RegularAt f) :
    c.report.decode.eval f=e.eval f := by
  change (_ && _)=true at hc
  obtain ⟨hcheck,he⟩ := Bool.and_eq_true_iff.mp hc
  rw [c.sound f hcheck hr,of_decide_eq_true he,eval_expand]

/-- Formal rational-function correctness needs no separately supplied pole
certificate: it follows from acceptance and faithful polynomial interpretation. -/
theorem Certificate.checked_formal (c : Certificate) (e : Expr) (f : Poly →+* K)
    (hf : Function.Injective f) (hc : c.checkAgainst e=true) :
    c.report.decode.eval f=e.eval f := by
  apply c.checked_expression e f hc
  exact c.check_regular f hf (Bool.and_eq_true_iff.mp hc).1

/-- The formal coefficient field. This supplies the faithful embedding
without asking callers to assume any nonvanishing fact. -/
abbrev FormalField := FractionRing Poly

noncomputable def formalMap : Poly →+* FormalField := algebraMap Poly FormalField

theorem Certificate.checked_rational_function (c : Certificate) (e : Expr)
    (hc : c.checkAgainst e=true) :
    c.report.decode.eval formalMap=e.eval formalMap :=
  c.checked_formal e formalMap (IsFractionRing.injective Poly FormalField) hc

end Wire
end JonesRec.SkeinUV.RationalReplay
#print axioms JonesRec.SkeinUV.RationalReplay.Wire.Certificate.checked_expression
#print axioms JonesRec.SkeinUV.RationalReplay.Wire.Certificate.checked_rational_function
