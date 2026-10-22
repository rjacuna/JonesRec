import JonesRec.SkeinUV.ProducerSyntax
import JonesRec.SkeinUV.ProducerNativeExpression

/-! A finite checker for the complete producer circuit. Every scalar occurrence
must resolve to a checked export. Missing entries reject the entire output;
there is no fallback. Soundness is uniform in diagrams and their sizes. -/
namespace JonesRec.SkeinUV.Producer
namespace Certificate
open RationalReplay RationalReplay.Wire

/-- A wire fraction as a transparent arithmetic expression. -/
def polynomialExpression (p : Wire.Polynomial) : RationalReplay.Expr :=
  RationalReplay.Expr.sum (p.map fun row => .mul (.constant row.2) (.monomial row.1))
def fractionExpression (p : Wire.Fraction) : RationalReplay.Expr :=
  .mul (polynomialExpression p.numerator) (.inv (polynomialExpression p.denominator))

variable {K C : Type*} [Field K] [DecidableEq C]

theorem polynomialExpression_eval (p : Wire.Polynomial) (f : Poly →+* K) :
    (polynomialExpression p).eval f=f (Wire.polynomial p) := by
  induction p with
  | nil => simp [polynomialExpression,RationalReplay.Expr.eval_sum,Wire.polynomial]
  | cons row rows ih =>
    simp only [polynomialExpression,List.map_cons,RationalReplay.Expr.sum,List.foldr_cons,
      RationalReplay.Expr.eval,Wire.polynomial,map_add]
    have hm : AddMonoidAlgebra.single (0:Key) row.2 * AddMonoidAlgebra.single row.1 (1:ℚ) =
        AddMonoidAlgebra.single row.1 row.2 := by simp [AddMonoidAlgebra.single_mul_single]
    rw [← map_mul,hm]
    exact congrArg (fun x => f (AddMonoidAlgebra.single row.1 row.2)+x) ih

theorem fractionExpression_eval (p : Wire.Fraction) (f : Poly →+* K) :
    (fractionExpression p).eval f=p.decode.eval f := by
  simp [fractionExpression,RationalReplay.Expr.eval,polynomialExpression_eval,
    Wire.Fraction.decode,RationalReplay.Fraction.eval,div_eq_mul_inv]

/-- The table can be backed by any finite map. `none` is always a rejection. -/
def resolve (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) : Syntax.Expr C → Option RationalReplay.Expr
  | .constant q => some (.constant q)
  | .atom q => do
    let c ← table q
    if c.checkAgainst (spec q) then some (fractionExpression c.report) else none
  | .add x y => do return .add (← resolve spec table x) (← resolve spec table y)
  | .mul x y => do return .mul (← resolve spec table x) (← resolve spec table y)
  | .pow x n => do return .pow (← resolve spec table x) n

/-- Certificate regularity is needed only at numerical specialization.
In the formal fraction field it follows from successful finite checks. -/
theorem resolve_sound (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (e : Syntax.Expr C)
    (out : RationalReplay.Expr) (h : resolve spec table e=some out)
    (f : Poly →+* K)
    (regular : ∀ q c, table q=some c → c.checkAgainst (spec q)=true → c.RegularAt f) :
    out.eval f=e.eval (f.comp (algebraMap ℚ Poly)) (fun q => (spec q).eval f) := by
  induction e generalizing out with
  | constant q => simp [resolve] at h; subst out; rfl
  | atom q =>
    cases ht : table q with
    | none => simp [resolve,ht] at h
    | some c =>
      by_cases hc : c.checkAgainst (spec q)=true
      · simp [resolve,ht,hc] at h
        subst out
        exact (fractionExpression_eval c.report f).trans
          (c.checked_expression (spec q) f hc (regular q c ht hc))
      · simp [resolve,ht,hc] at h
  | add x y ix iy =>
    cases hx : resolve spec table x <;> cases hy : resolve spec table y <;>
      simp [resolve,hx,hy] at h
    subst out
    simp only [RationalReplay.Expr.eval,Syntax.Expr.eval]
    rw [ix _ hx,iy _ hy]
  | mul x y ix iy =>
    cases hx : resolve spec table x <;> cases hy : resolve spec table y <;>
      simp [resolve,hx,hy] at h
    subst out
    simp only [RationalReplay.Expr.eval,Syntax.Expr.eval]
    rw [ix _ hx,iy _ hy]
  | pow x n ix =>
    cases hx : resolve spec table x <;> simp [resolve,hx] at h
    subst out
    simp only [RationalReplay.Expr.eval,Syntax.Expr.eval]
    rw [ix _ hx]

/-- A final report checks the actual complete circuit, after all scalar
lookups. It cannot certify a proper prefix or silently omit a column. -/
def checkColumn (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (e : Syntax.Expr C)
    (report : Wire.Certificate) : Bool :=
  match resolve spec table e with
  | none => false
  | some out => report.checkAgainst out

theorem checkColumn_sound (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (e : Syntax.Expr C)
    (report : Wire.Certificate) (h : checkColumn spec table e report=true)
    (f : Poly →+* K)
    (regular : ∀ q c, table q=some c → c.checkAgainst (spec q)=true → c.RegularAt f)
    (hr : report.RegularAt f) :
    report.report.decode.eval f=
      e.eval (f.comp (algebraMap ℚ Poly)) (fun q => (spec q).eval f) := by
  cases he : resolve spec table e with
  | none => simp [checkColumn,he] at h
  | some out =>
    simp only [checkColumn,he] at h
    exact (report.checked_expression out f h hr).trans (resolve_sound spec table e out he f regular)

structure Diagram (C : Type*) where
  initial : List C
  left : List Morse.Event
  right : List Morse.Event
  root : C
  position : ℕ
  size : ℕ
  framing : ℤ
  count : ℕ

def Diagram.circuit (D : Diagram C) (g : Geometry C) : List (Syntax.Expr C) :=
  Syntax.columns g (Syntax.scalars C) D.initial D.left D.right D.root D.position D.size D.framing D.count

def Diagram.run (D : Diagram C) (g : Geometry C) (s : Scalars C K) : List K :=
  Producer.columns g s D.initial D.left D.right D.root D.position D.size D.framing D.count

/-- Equal lengths are mandatory; a truncated zip cannot pass this check. -/
def check (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (D : Diagram C) (g : Geometry C)
    (reports : List Wire.Certificate) : Bool :=
  decide (reports.length=(D.circuit g).length) &&
    ((D.circuit g).zip reports).all (fun row => checkColumn spec table row.1 row.2)

theorem check_sound (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (D : Diagram C) (g : Geometry C)
    (reports : List Wire.Certificate) (h : check spec table D g reports=true)
    (f : Poly →+* K)
    (regular : ∀ q c, table q=some c → c.checkAgainst (spec q)=true → c.RegularAt f)
    (hr : ∀ c ∈ reports, c.RegularAt f) :
    reports.map (fun c => c.report.decode.eval f)=
      D.run g (Syntax.evalScalars (f.comp (algebraMap ℚ Poly))
        (fun q => (spec q).eval f) (Syntax.scalars C)) := by
  obtain ⟨hlen,hall⟩ := Bool.and_eq_true_iff.mp h
  have heq : reports.map (fun c => c.report.decode.eval f)=
      (D.circuit g).map (Syntax.Expr.eval (f.comp (algebraMap ℚ Poly)) (fun q => (spec q).eval f)) := by
    apply List.ext_getElem
    · simpa using of_decide_eq_true hlen
    · intro i hi hj
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map]
      have hz : i < ((D.circuit g).zip reports).length := by
        simpa only [List.length_zip] using Nat.lt_min.mpr ⟨hj,hi⟩
      have hm : ((D.circuit g)[i],reports[i]) ∈ (D.circuit g).zip reports := by
        simpa only [List.getElem_zip] using (List.getElem_mem (l := (D.circuit g).zip reports) hz)
      have hc := List.all_eq_true.mp hall _ hm
      exact checkColumn_sound spec table _ _ hc f regular (hr _ (List.getElem_mem hi))
  rw [heq]
  exact Syntax.columns_eval _ _ _ _ _ _ _ _ _ _ _ _

/-- Symbolic acceptance supplies its own pole guards. This theorem is over
rational functions, and does not test a finite collection of color values. -/
theorem check_formal (spec : Syntax.Query C → RationalReplay.Expr)
    (table : Syntax.Query C → Option Wire.Certificate) (D : Diagram C) (g : Geometry C)
    (reports : List Wire.Certificate) (h : check spec table D g reports=true) :
    reports.map (fun c => c.report.decode.eval formalMap)=
      D.run g (Syntax.evalScalars (formalMap.comp (algebraMap ℚ Poly))
        (fun q => (spec q).eval formalMap) (Syntax.scalars C)) := by
  apply check_sound spec table D g reports h formalMap
  · intro q c ht hc
    exact c.check_regular formalMap (IsFractionRing.injective Poly FormalField)
      (Bool.and_eq_true_iff.mp hc).1
  · intro c hc
    obtain ⟨hlen,hall⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have hj : i < (D.circuit g).length := by
      have he := of_decide_eq_true hlen
      omega
    have hz : i < ((D.circuit g).zip reports).length := by
      simpa only [List.length_zip] using Nat.lt_min.mpr ⟨hj,hi⟩
    have hm : ((D.circuit g)[i],reports[i]) ∈ (D.circuit g).zip reports := by
      simpa only [List.getElem_zip] using (List.getElem_mem (l := (D.circuit g).zip reports) hz)
    have hcol := List.all_eq_true.mp hall _ hm
    cases he : resolve spec table ((D.circuit g)[i]) with
    | none => simp [checkColumn,he] at hcol
    | some out =>
      simp only [checkColumn,he] at hcol
      exact (reports[i]).check_regular formalMap (IsFractionRing.injective Poly FormalField)
        (Bool.and_eq_true_iff.mp hcol).1

/-- Instantiating the reference with the native scalar formulas gives a
whole-diagram statement: no coefficient equality, trace, or intermediate
frontier equality is a hypothesis. The remaining guards exclude actual poles. -/
theorem check_native (D : Diagram ℕ) (a : ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate) (reports : List Wire.Certificate)
    (h : check (NativeExpression.query a D.root) table D nativeGeometry reports=true)
    (f : ℚ →+* K) (A : Kˣ)
    (regular : ∀ q c, table q=some c →
      c.checkAgainst (NativeExpression.query a D.root q)=true →
      c.RegularAt (evalPoly f A 1 1))
    (hr : ∀ c ∈ reports, c.RegularAt (evalPoly f A 1 1)) :
    reports.map (fun c => c.report.decode.eval (evalPoly f A 1 1))=
      D.run nativeGeometry (nativeScalars (A:K) a D.root) := by
  have he := check_sound (NativeExpression.query a D.root) table D nativeGeometry reports h
    (evalPoly f A 1 1) regular hr
  have hv : (fun q => (NativeExpression.query a D.root q).eval (evalPoly f A 1 1))=
      (fun q => q.value (nativeScalars (A:K) a D.root)) := by
    funext q
    exact NativeExpression.eval_query f A 1 1 a D.root q
  rw [hv] at he
  have hs : Syntax.evalScalars ((evalPoly f A 1 1).comp (algebraMap ℚ Poly))
      (fun q => q.value (nativeScalars (A:K) a D.root)) (Syntax.scalars ℕ)=
      nativeScalars (A:K) a D.root := rfl
  simpa only [hs] using he

end Certificate
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.Certificate.check_sound
