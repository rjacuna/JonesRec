import JonesRec.SkeinUV.ProducerAssembly

/-! Source-pinned affine primitives. The request contains diagrams, scalar
reports and Racah interval witnesses. It cannot replace the scalar formulas
or the channel enumeration with an arbitrary function. -/
namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay AffineNorm
noncomputable section
local instance (l : Label) : Decidable l.AllEven := by unfold Label.AllEven; infer_instance
local instance (l : Label) : Decidable l.SignAccepted := by unfold Label.SignAccepted; infer_instance

/-- Python tuple ordering in the chamber a >> b >> 1. -/
def le (x y : Label) : Bool :=
  if x.a=y.a then if x.b=y.b then decide (x.c≤y.c) else decide (x.b≤y.b)
  else decide (x.a≤y.a)
def sub (x y : Label) : Label := x.add y.neg
def abs (x : Label) : Label := if le (Label.constant 0) x then x else x.neg
def admissible (a b c : Label) : Bool :=
  decide (((a.add b).add c).AllEven) && le (abs (sub a b)) c && le c (a.add b)

def channels (a b : Label) : Option (List Label) :=
  if a.a=0 ∧ a.b=0 then
    some (((List.range (a.c+1).toNat).map fun k => b.add (Label.constant (-a.c+2*k))).filter
      (admissible a b))
  else if b.a=0 ∧ b.b=0 then
    some (((List.range (b.c+1).toNat).map fun k => a.add (Label.constant (-b.c+2*k))).filter
      (admissible a b))
  else none

def intersect (a b c d : Label) : Option (List Label) :=
  match channels a b with
  | some xs => some (xs.filter (admissible c d))
  | none => (channels c d).map (fun xs => xs.filter (admissible a b))

def geometry : Geometry Label :=
  ⟨Label.constant 0,Label.constant 1,fun a b c d => (intersect a b c d).getD []⟩

/-- The same rejection conditions as Rat.fact and Rat.value. -/
def programAccepted (p : Program) : Prop :=
  p.parity.SignAccepted ∧ AffineRat.Balanced p.facts ∧
    ∀ l ∈ p.facts.support, l.LexNonnegative

instance (p : Program) : Decidable (programAccepted p) := Classical.propDecidable _

def counter (p : Program) : Option RationalReplay.Expr :=
  if programAccepted p then some (AffineExpression.counter p) else none

def vertex (a b c : Label) : Option Program :=
  if admissible a b c then some ((Program.theta a b c).mul (Program.delta c).inv) else none

def chain : Label → List Label → List Label → Option (Label × Program)
  | previous, [], [] => some (previous,Program.one)
  | previous, color::colors, total::totals => do
    let vertexProgram ← vertex previous color total
    let rest ← chain total colors totals
    return (rest.1,vertexProgram.mul rest.2)
  | _, _, _ => none

def norm (a root : Label) (colors state : List Label) (p n : ℕ) : Option Program := do
  if ¬(1≤p ∧ 1≤n ∧ p+n≤colors.length ∧ state.length+1=colors.length) then none else
  let leftPart ← chain (colors.headD (Label.constant 0)) ((colors.drop 1).take (p-1)) (state.take (p-1))
  let block ← chain (colors.getD p (Label.constant 0)) ((colors.drop (p+1)).take (n-1)) ((state.drop (p-1)).take (n-1))
  let terminal := state.getD (p+n-2) (Label.constant 0)
  let join ← vertex leftPart.1 block.1 terminal
  let suffix ← chain terminal (colors.drop (p+n)) (state.drop (p+n-1))
  if admissible a a root then
    return (((leftPart.2.mul block.2).mul join).mul suffix.2).mul
      ((Program.theta a a root).inv.mul (Program.delta root))
  else none

def square (l : Label) : List ℤ :=
  [l.a*l.a,l.b*l.b,2*l.a*l.b,2*l.a*l.c+2*l.a,2*l.b*l.c+2*l.b,l.c*l.c+2*l.c]

def twist (a b c : Label) (positive : Bool) : Option RationalReplay.Expr :=
  let qa := square a; let qb := square b; let qc := square c
  let q := (qc.zip (qa.zip qb)).map fun x => x.1-x.2.1-x.2.2
  let exponent : Label := ⟨q.getD 3 0,q.getD 4 0,q.getD 5 0⟩
  let parity := (sub (a.add b) c).half
  if q.take 3=[0,0,0] ∧ exponent.AllEven ∧ (sub (a.add b) c).AllEven ∧ parity.SignAccepted then
    let result := RationalReplay.Expr.mul ((RationalReplay.Expr.constant (-1)).zpow parity.c)
      (AffineExpression.power exponent.half)
    some (if positive then result else .inv result)
  else none

/-- Bounds carry source max/min and finite-span checks, not scalar equalities. -/
abbrev BoundsTable := ∀ a b i c d j : Label, Option (AffineRacah.Bounds ⟨a,b,i,c,d,j⟩)

def spec (a root : Label) (bounds : BoundsTable) : Syntax.Query Label → Option RationalReplay.Expr
  | .recouple x b i c d j =>
    if admissible x b i && admissible c d i && admissible x d j && admissible b c j then do
      let r ← bounds x b i c d j
      if (AffineRacah.programs ⟨x,b,i,c,d,j⟩ r).all (fun p => decide (programAccepted p)) then
        some (AffineExpression.racah ⟨x,b,i,c,d,j⟩ r)
      else none
    else some (.constant 0)
  | .twist x b c sign => twist x b c sign
  | .delta x => counter (Program.delta x)
  | .norm colors state p n => (norm a root colors state p n).bind counter
  | .eigen x => some (.neg (.add (AffineExpression.power ((x.add x).add (Label.constant 2)))
      (.inv (AffineExpression.power ((x.add x).add (Label.constant 2))))))
  | .frame f => some ((RationalReplay.Expr.neg (.monomial (3,0,0))).zpow f)

/-- Unsupported scalar metadata cannot silently become a zero coefficient. -/
def checkedTable (a root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate) (q : Syntax.Query Label) : Option Wire.Certificate := do
  let e ← spec a root bounds q
  let c ← table q
  if c.checkAgainst e then some c else none

def job (a : Label) (D : Certificate.Diagram Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate) (arithmetic : Syntax.Expr Label → Option Wire.Fraction) : Certificate.Job Label where
  diagram := D
  geometry := geometry
  spec q := (spec a D.root bounds q).getD (.constant 0)
  table := checkedTable a D.root bounds table
  arithmetic := arithmetic

structure RawDiagram where
  events : List Morse.Event
  framing : ℤ
  count : ℕ

/-- Check precisely the structural bounds and equal-color caps before any
scalar execution. Block markers are handled only by the outer split. -/
def boundary : List Label → List Morse.Event → Option (List Label)
  | colors, [] => some colors
  | colors, event::events =>
    let accepted := match event with
      | .crossing k _ => decide (1≤k ∧ k<colors.length)
      | .cup p => decide (p≤colors.length)
      | .cap p => decide (p+1<colors.length ∧
          colors.getD p (Label.constant 0)=colors.getD (p+1) (Label.constant 0))
      | .block _ _ => false
    if accepted then boundary (nextColors geometry colors event) events else none

/-- Both halves, the common boundary and block location are derived from the
original instruction list. Clients cannot supply a different right traversal. -/
def RawDiagram.compile (R : RawDiagram) (a root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate)
    (arithmetic : Syntax.Expr Label → Option Wire.Fraction) : Option (Certificate.Job Label) := do
  let cut ← Morse.cut R.events
  let leftBoundary ← boundary [a,a] cut.left
  let rightBoundary ← boundary [a,a] (Morse.reverseEvents cut.right)
  if leftBoundary=rightBoundary ∧ 1≤cut.position ∧ 1≤cut.count ∧
      cut.position+cut.count≤leftBoundary.length then
    some (job a ⟨[a,a],cut.left,Morse.reverseEvents cut.right,root,
      cut.position,cut.count,R.framing,R.count⟩ bounds table arithmetic)
  else none

end
end JonesRec.SkeinUV.Producer.Affine
