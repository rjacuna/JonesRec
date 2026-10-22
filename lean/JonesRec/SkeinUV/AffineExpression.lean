import JonesRec.SkeinUV.RationalExpression
import JonesRec.SkeinUV.AffineRacahNative
import Mathlib.Data.Prod.Lex

/-! Compile the source's complete Counter and Racah formulas to rational
arithmetic syntax. The syntax is independent of any exported claimed value. -/
namespace JonesRec.SkeinUV.AffineExpression
open RationalReplay
noncomputable section

private abbrev keyOrder : LinearOrder AffineRat.Key :=
  LinearOrder.lift' (fun k => toLex k) (fun _ _ h => by simpa using h)
private abbrev labelOrder : LinearOrder Label :=
  LinearOrder.lift' (fun l : Label => toLex (l.a,toLex (l.b,l.c))) (by
    intro x y h
    have he : (x.a,(x.b,x.c))=(y.a,(y.b,y.c)) := by simpa using h
    cases x; cases y; simp_all)
private abbrev keyLE : AffineRat.Key → AffineRat.Key → Prop := keyOrder.le
local instance : DecidableRel keyLE := keyOrder.toDecidableLE
local instance : Std.Total keyLE := ⟨keyOrder.le_total⟩
local instance : Std.Antisymm keyLE := ⟨keyOrder.le_antisymm⟩
local instance : IsTrans AffineRat.Key keyLE := ⟨keyOrder.le_trans⟩
local instance : LinearOrder Label := labelOrder

/-- Mathlib insertion sort has structural reduction, so the kernel can check
literal exports without a native evaluator for merge sort's well-founded recursion. -/
def insertionSorted {α : Type*} (s : Finset α) (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] : List α :=
  Quot.liftOn s.val (List.insertionSort r) (fun _ _ h =>
    ((List.perm_insertionSort r _).trans (h.trans (List.perm_insertionSort r _).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort r _) (List.pairwise_insertionSort r _))

theorem insertionSorted_eq_sort {α : Type*} (s : Finset α) (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] :
    insertionSorted s r=s.sort r := by
  unfold insertionSorted Finset.sort
  generalize s.val = m
  exact Quot.inductionOn m (fun l => (List.mergeSort_eq_insertionSort r l).symm)

def power (l : Label) : Expr := .monomial (l.c,l.a,l.b)
def qi (l : Label) : Expr :=
  .mul (.add (power (l.add l)) (.neg (.inv (power (l.add l)))))
    (.inv (.add (power (Label.constant 2)) (.neg (power (Label.constant (-2))))))

def tail (base : Label) (len : ℕ) : Expr :=
  Expr.prod ((List.range len).map fun (k : ℕ) => qi (base.add (Label.constant ((k:ℤ)+1))))
def factorial (n : ℕ) : Expr :=
  Expr.prod ((List.range n).map fun (k : ℕ) => qi (Label.constant ((k:ℤ)+1)))

def counter (p : AffineNorm.Program) : Expr :=
  .mul ((Expr.constant (-1)).zpow p.parity.c)
    (Expr.prod ((insertionSorted (AffineRat.keys p.facts) keyLE).map fun k =>
      Expr.prod ((insertionSorted (AffineRat.fiber p.facts k) (· ≤ ·)).map fun l =>
        (if k=(0,0) then factorial l.c.toNat
         else tail (AffineRat.base p.facts k) (l.c-AffineRat.lowest p.facts k).toNat).zpow (p.facts l))))

def racah (s : AffineRacah.Input) (r : AffineRacah.Bounds s) : Expr :=
  Expr.sum ((AffineRacah.programs s r).map counter)

variable {K : Type*} [Field K]

theorem eval_constant (f : ℚ →+* K) (A u v : Kˣ) (q : ℚ) :
    (Expr.constant q).eval (evalPoly f A u v)=f q := by
  simp [Expr.eval,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,powers]

theorem eval_power (f : ℚ →+* K) (A u v : Kˣ) (l : Label) :
    (power l).eval (evalPoly f A u v)=(Label.power A u v l:Kˣ) := by
  simp only [power,Expr.eval,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,map_one,one_mul,powers]
  simp [Label.power,Units.val_mul,mul_comm,mul_left_comm,mul_assoc]

theorem eval_qi (f : ℚ →+* K) (A u v : Kˣ) (l : Label) :
    (qi l).eval (evalPoly f A u v)=genericQi A u v l := by
  simp only [qi,Expr.eval,eval_power]
  simp [genericQi,Label.constant,Label.power,Units.val_zpow_eq_zpow_val,zpow_neg,zpow_ofNat,div_eq_mul_inv,sub_eq_add_neg]

theorem eval_tail (f : ℚ →+* K) (A u v : Kˣ) (base : Label) (n : ℕ) :
    (tail base n).eval (evalPoly f A u v)=genericTail A u v base n := by
  simp only [tail,Expr.eval_prod,List.map_map,Function.comp_def,eval_qi,genericTail]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]

theorem eval_factorial (f : ℚ →+* K) (A u v : Kˣ) (n : ℕ) :
    (factorial n).eval (evalPoly f A u v)=genericConstantFactorial A u v n := by
  simp only [factorial,Expr.eval_prod,List.map_map,Function.comp_def,eval_qi,genericConstantFactorial]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]

theorem eval_counter (f : ℚ →+* K) (A u v : Kˣ) (p : AffineNorm.Program) :
    (counter p).eval (evalPoly f A u v)=p.generic A u v := by
  change ((Expr.constant (-1)).zpow p.parity.c).eval (evalPoly f A u v) *
    (Expr.prod _).eval (evalPoly f A u v) = _
  rw [Expr.eval_zpow,eval_constant,map_neg,map_one,Expr.eval_prod]
  simp only [List.map_map,Function.comp_def,AffineNorm.Program.generic,AffineRat.value]
  congr 1
  simp only [insertionSorted_eq_sort]
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  apply Finset.prod_congr rfl
  intro k hk
  rw [Expr.eval_prod]
  simp only [List.map_map,Function.comp_def,Expr.eval_zpow]
  split_ifs <;> rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset] <;>
    apply Finset.prod_congr rfl <;> intro l hl <;> simp [eval_factorial,eval_tail]

theorem eval_racah (f : ℚ →+* K) (A u v : Kˣ) (s : AffineRacah.Input) (r : AffineRacah.Bounds s) :
    (racah s r).eval (evalPoly f A u v)=AffineRacah.value s r A u v := by
  simp only [racah,Expr.eval_sum,AffineRacah.value,List.map_map,Function.comp_def,eval_counter]

end
end JonesRec.SkeinUV.AffineExpression
#print axioms JonesRec.SkeinUV.AffineExpression.eval_counter
#print axioms JonesRec.SkeinUV.AffineExpression.eval_racah
