import JonesRec.SkeinUV.AffineRat
import JonesRec.SkeinUV.IntegerRecoupling
import JonesRec.SkeinUV.ProductionTree

/-! Compile affine theta/Delta norm expressions into the Counter modeled by
AffineRat, then specialize the whole Counter, including cancellations shared
between different vertices. Per-vertex generic sign acceptance is not assumed.
-/
namespace JonesRec.SkeinUV.AffineNorm
open AffineRat

structure Program where
  facts : Label →₀ ℤ
  parity : Label

namespace Program
noncomputable section

def mul (x y : Program) : Program := ⟨x.facts+y.facts, x.parity.add y.parity⟩
def inv (x : Program) : Program := ⟨-x.facts, x.parity.neg⟩
def fact (l : Label) : Program := ⟨Finsupp.single l 1, Label.constant 0⟩
def sign (l : Label) : Program := ⟨0,l⟩
def one : Program := ⟨0,Label.constant 0⟩

variable {K : Type*} [Field K]
noncomputable def eval (x : Program) (A : Kˣ) (a b : ℤ) : K :=
  integerValue x.facts x.parity A a b
noncomputable def generic (x : Program) (A u v : Kˣ) : K := value x.facts x.parity A u v

theorem eval_mul (x y : Program) (A : Kˣ) (a b : ℤ)
    (hq : ∀ n, quantumFactorial A n ≠ 0) :
    (x.mul y).eval A a b = x.eval A a b * y.eval A a b := by
  have hp := Finsupp.prod_add_index (f := x.facts) (g := y.facts)
    (h := fun l e => quantumFactorial A (l.evaluate a b).toNat ^ e)
    (fun _ _ => zpow_zero _) (fun l _ i j => zpow_add₀ (hq _) i j)
  simp only [Finsupp.prod] at hp
  simp only [eval, integerValue, mul, Label.evaluate_add]
  rw [hp, zpow_add₀ (by simp)]
  ring

theorem eval_inv (x : Program) (A : Kˣ) (a b : ℤ) :
    x.inv.eval A a b = (x.eval A a b)⁻¹ := by
  have hp := Finsupp.prod_neg_index (g := x.facts)
    (h := fun l e => quantumFactorial A (l.evaluate a b).toNat ^ e) (fun _ => zpow_zero _)
  simp only [Finsupp.prod] at hp
  simp only [eval, integerValue, inv, Label.evaluate_neg]
  rw [hp]
  simp only [zpow_neg, Finset.prod_inv_distrib, mul_inv_rev]
  ring

@[simp] theorem eval_fact (l : Label) (A : Kˣ) (a b : ℤ) :
    (fact l).eval A a b = quantumFactorial A (l.evaluate a b).toNat := by
  simp only [eval, integerValue, fact, Label.evaluate_constant, zpow_zero, one_mul]
  change (Finsupp.single l (1:ℤ)).prod (fun l e => quantumFactorial A (l.evaluate a b).toNat ^ e) = _
  rw [Finsupp.prod_single_index (zpow_zero _)]
  simp

@[simp] theorem eval_sign (l : Label) (A : Kˣ) (a b : ℤ) :
    (sign l).eval A a b = (-1:K)^l.evaluate a b := by
  simp [eval, integerValue, sign]

@[simp] theorem eval_one (A : Kˣ) (a b : ℤ) : one.eval A a b = 1 := by
  simp [eval, integerValue, one]

/-- The seven factorial entries and sign emitted by generic.theta. -/
def thetaArms (m n p : Label) : Program :=
  (((((((sign ((m.add n).add p)).mul
    (fact (((m.add n).add p).add (Label.constant 1)))).mul
    (fact m)).mul (fact n)).mul (fact p)).mul
    (fact (m.add n)).inv).mul (fact (n.add p)).inv).mul (fact (m.add p)).inv

def delta (l : Label) : Program :=
  ((sign l).mul (fact (l.add (Label.constant 1)))).mul (fact l).inv

theorem thetaArms_eval (m n p : Label) (A : Kˣ) (a b : ℤ)
    (mi ni pi : ℕ) (hm : m.evaluate a b = (mi:ℤ))
    (hn : n.evaluate a b = (ni:ℤ)) (hp : p.evaluate a b = (pi:ℤ))
    (hq : ∀ j, quantumFactorial A j ≠ 0) :
    (thetaArms m n p).eval A a b = IntegerRecoupling.thetaArms A mi ni pi := by
  simp only [thetaArms, eval_mul _ _ A a b hq, eval_inv, eval_fact, eval_sign,
    Label.evaluate_add, Label.evaluate_constant, hm, hn, hp]
  simp only [← Int.natCast_add, ← Int.natCast_one, Int.toNat_natCast,
    zpow_natCast, IntegerRecoupling.thetaArms]

theorem delta_eval (l : Label) (A : Kˣ) (a b : ℤ) (n : ℕ)
    (hl : l.evaluate a b = (n:ℤ)) (hq : ∀ j, quantumFactorial A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0) :
    (delta l).eval A a b = Engine.loop (A:K) n := by
  classical
  simp only [delta, eval_mul _ _ A a b hq, eval_inv, eval_fact, eval_sign,
    Label.evaluate_add, Label.evaluate_constant, hl]
  have he := IntegerRecoupling.delta_ratio_eq A n hden (hq n)
  simpa [div_eq_mul_inv, ← Int.natCast_add, IntegerRecoupling.thetaArms] using he

/-- The production half-arm formula, before any specialization. -/
def theta (x y z : Label) : Program := thetaArms
  ((x.add y).add z.neg).half ((y.add z).add x.neg).half ((x.add z).add y.neg).half

/-- Every coefficientwise-even production triangle admits precisely the
half-arm reconstruction needed by the affine tree representation. -/
theorem half_arm_decomposition (x y z : Label)
    (h : ((x.add y).add z).AllEven) :
    let m := ((x.add y).add z.neg).half
    let n := ((y.add z).add x.neg).half
    let p := ((x.add z).add y.neg).half
    x = m.add p ∧ y = m.add n ∧ z = n.add p := by
  cases x; cases y; cases z
  dsimp [Label.AllEven, Label.add] at h
  rcases h with ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩
  dsimp [Label.half, Label.add, Label.neg]
  constructor
  · congr 1 <;> omega
  · constructor <;> congr 1 <;> omega

theorem theta_of_arms (m n p : Label) :
    theta (m.add p) (m.add n) (n.add p) = thetaArms m n p := by
  have h1 : (((m.add p).add (m.add n)).add (n.add p).neg).half = m := by
    cases m; cases n; cases p
    simp only [Label.add, Label.neg, Label.half]
    congr 1 <;> omega
  have h2 : (((m.add n).add (n.add p)).add (m.add p).neg).half = n := by
    cases m; cases n; cases p
    simp only [Label.add, Label.neg, Label.half]
    congr 1 <;> omega
  have h3 : (((m.add p).add (n.add p)).add (m.add n).neg).half = p := by
    cases m; cases n; cases p
    simp only [Label.add, Label.neg, Label.half]
    congr 1 <;> omega
  simp only [theta, h1, h2, h3]

end
end Program
/-- Affine trees with explicit integer half-arms. The local equalities below
bind these arms to the actual child labels used by generic.theta. -/
inductive Tree where
  | leaf (color : Label)
  | join (m n p : Label) (left right : Tree)

namespace Tree

def color : Tree → Label
  | .leaf c => c
  | .join _ n p _ _ => n.add p

def Supported (a b : ℤ) : Tree → Prop
  | .leaf c => 0 ≤ c.evaluate a b
  | .join m n p l r => Supported a b l ∧ Supported a b r ∧
      l.color = m.add p ∧ r.color = m.add n ∧
      0 ≤ m.evaluate a b ∧ 0 ≤ n.evaluate a b ∧ 0 ≤ p.evaluate a b

noncomputable def compile : Tree → Program
  | .leaf _ => Program.one
  | .join _ n p l r => ((compile l).mul (compile r)).mul
      ((Program.theta l.color r.color (n.add p)).mul (Program.delta (n.add p)).inv)

def specialize (a b : ℤ) : Tree → TLC.BinaryFusionTree
  | .leaf c => .leaf (c.evaluate a b).toNat
  | .join _ n p l r => .join ((n.add p).evaluate a b).toNat
      (specialize a b l) (specialize a b r)

theorem specialize_color (t : Tree) (a b : ℤ) :
    (t.specialize a b).colour = (t.color.evaluate a b).toNat := by
  cases t <;> rfl

theorem supported_admissible (t : Tree) (a b : ℤ) (h : t.Supported a b) :
    (t.specialize a b).Admissible := by
  induction t with
  | leaf c => trivial
  | join m n p l r il ir =>
    rcases h with ⟨hl,hr,hcl,hcr,hm,hn,hp⟩
    have hmp : (m.evaluate a b + p.evaluate a b).toNat =
        (m.evaluate a b).toNat + (p.evaluate a b).toNat := by omega
    have hmn : (m.evaluate a b + n.evaluate a b).toNat =
        (m.evaluate a b).toNat + (n.evaluate a b).toNat := by omega
    have hnp : (n.evaluate a b + p.evaluate a b).toNat =
        (n.evaluate a b).toNat + (p.evaluate a b).toNat := by omega
    simp only [specialize, TLC.BinaryFusionTree.Admissible, specialize_color,
      hcl, hcr, Label.evaluate_add, hmp, hmn, hnp]
    exact ⟨il hl, ir hr, by omega, by omega, by omega, by omega⟩

variable {K : Type*} [Field K]

/-- The ungrouped factorial program specializes to the integer-colour norm.
The equality of whole programs is proved, not included in Supported. -/
theorem compile_eval (t : Tree) (A : Kˣ) (a b : ℤ)
    (ht : t.Supported a b) (hq : ∀ j, quantumFactorial A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0) :
    t.compile.eval A a b = ProductionTree.product (Engine.theta (A:K)) (Engine.loop (A:K))
      (t.specialize a b) := by
  classical
  induction t with
  | leaf c => simp [compile, specialize, ProductionTree.product]
  | join m n p l r il ir =>
    rcases ht with ⟨hl,hr,hcl,hcr,hm,hn,hp⟩
    have hem : m.evaluate a b = ((m.evaluate a b).toNat : ℤ) := (Int.toNat_of_nonneg hm).symm
    have hen : n.evaluate a b = ((n.evaluate a b).toNat : ℤ) := (Int.toNat_of_nonneg hn).symm
    have hep : p.evaluate a b = ((p.evaluate a b).toNat : ℤ) := (Int.toNat_of_nonneg hp).symm
    have hez : (n.add p).evaluate a b =
        (((n.evaluate a b).toNat + (p.evaluate a b).toNat : ℕ):ℤ) := by
      rw [Label.evaluate_add]
      exact (congrArg₂ (fun x y : ℤ => x+y) hen hep).trans (Int.natCast_add _ _).symm
    have htheta := Program.thetaArms_eval m n p A a b _ _ _ hem hen hep hq
    rw [IntegerRecoupling.thetaArms_eq A _ _ _ hden] at htheta
    have hdelta := Program.delta_eval (n.add p) A a b _ hez hq hden
    simp only [compile, Program.eval_mul _ _ A a b hq, Program.eval_inv,
      hcl, hcr, Program.theta_of_arms, htheta, hdelta, il hl, ir hr,
      specialize, ProductionTree.product, specialize_color, Label.evaluate_add]
    have hx : (m.evaluate a b + p.evaluate a b).toNat = (m.evaluate a b).toNat + (p.evaluate a b).toNat := by omega
    have hy : (m.evaluate a b + n.evaluate a b).toNat = (m.evaluate a b).toNat + (n.evaluate a b).toNat := by omega
    rw [hx,hy]
    have hz : (n.evaluate a b + p.evaluate a b).toNat = (n.evaluate a b).toNat + (p.evaluate a b).toNat := by omega
    rw [hz]
    simp only [div_eq_mul_inv]

/-- Affine grouping and specialization are now connected all the way to the
integer norm, rather than just to individual quantum-factorial tails. -/
theorem generic_specialize (t : Tree) (A : Kˣ) (a b : ℤ) (N : ℕ)
    (ht : t.Supported a b) (hq : ∀ j, quantumFactorial A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hparity : t.compile.parity.SignAccepted) (hbal : Balanced t.compile.facts)
    (horders : ∀ l ∈ t.compile.facts.support,
      0 ≤ l.evaluate a b ∧ l.evaluate a b ≤ (N:ℤ))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ N → balanced A j ≠ 0) :
    t.compile.generic A (A^a) (A^b) =
      ProductionTree.product (Engine.theta (A:K)) (Engine.loop (A:K)) (t.specialize a b) := by
  rw [Program.generic, value_specialize _ _ A a b N hparity hbal horders hf hden]
  exact compile_eval t A a b ht hq hden

/-- Connect the affine production expression to the already-proved native TL
Gram scalar. No full-tree norm equality is an input hypothesis. -/
theorem generic_native_norm (t : Tree) (A : Kˣ) (a b : ℤ) (N : ℕ)
    (ht : t.Supported a b) (hq : ∀ j, quantumFactorial A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hparity : t.compile.parity.SignAccepted) (hbal : Balanced t.compile.facts)
    (horders : ∀ l ∈ t.compile.facts.support,
      0 ≤ l.evaluate a b ∧ l.evaluate a b ≤ (N:ℤ))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ N → balanced A j ≠ 0)
    (T : TLC.TLCat K) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ j ≤ (t.specialize a b).width, JW.Δ T.δ j ≠ 0) :
    t.compile.generic A (A^a) (A^b) = (t.specialize a b).norm T hδ := by
  rw [generic_specialize t A a b N ht hq hden hparity hbal horders hf]
  exact (ProductionTree.norm_eq_engine_product (t.specialize a b) T (A:K)
    (Units.ne_zero A) (by simpa only [zpow_ofNat] using hden) hδA hδ (supported_admissible t a b ht) hΔ).symm

/-- Accumulate the external theta/Delta normalization into the same Counter;
its generic sign and balance guards are checked after all cancellation. -/
noncomputable def normalized (t : Tree) (m n p : Label) : Program :=
  t.compile.mul ((Program.delta t.color).mul (Program.thetaArms m n p).inv)

theorem normalized_generic_native (t : Tree) (m n p : Label)
    (A : Kˣ) (a b : ℤ) (N mi ni pi : ℕ)
    (ht : t.Supported a b) (hq : ∀ j, quantumFactorial A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hm : m.evaluate a b = (mi:ℤ)) (hn : n.evaluate a b = (ni:ℤ))
    (hp : p.evaluate a b = (pi:ℤ))
    (hparity : (t.normalized m n p).parity.SignAccepted)
    (hbal : Balanced (t.normalized m n p).facts)
    (horders : ∀ l ∈ (t.normalized m n p).facts.support,
      0 ≤ l.evaluate a b ∧ l.evaluate a b ≤ (N:ℤ))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ N → balanced A j ≠ 0)
    (T : TLC.TLCat K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (hδA : T.δ = -((A:K)^(2:ℤ)+(A:K)^(-2:ℤ)))
    (hΔ : ∀ j ≤ (t.specialize a b).width, JW.Δ T.δ j ≠ 0) :
    (t.normalized m n p).generic A (A^a) (A^b) =
      T.pairH D (t.specialize a b).colour (t.specialize a b).width
        ((t.specialize a b).eval T hδ) ((t.specialize a b).eval T hδ) /
          Engine.theta (A:K) (mi+pi) (mi+ni) (ni+pi) := by
  classical
  rw [Program.generic, value_specialize _ _ A a b N hparity hbal horders hf hden]
  change (t.normalized m n p).eval A a b = _
  have hroot : t.color.evaluate a b = ((t.specialize a b).colour:ℤ) := by
    rw [specialize_color]
    have hnonneg : 0 ≤ t.color.evaluate a b := by
      cases t with
      | leaf c => exact ht
      | join m n p l r =>
        simp only [color, Label.evaluate_add]
        exact add_nonneg ht.2.2.2.2.2.1 ht.2.2.2.2.2.2
    exact (Int.toNat_of_nonneg hnonneg).symm
  have hd := Program.delta_eval t.color A a b _ hroot hq hden
  have htheta := Program.thetaArms_eval m n p A a b mi ni pi hm hn hp hq
  rw [IntegerRecoupling.thetaArms_eq A mi ni pi hden] at htheta
  rw [(t.specialize a b).eval_closed_norm T D hδ (supported_admissible t a b ht) hΔ,
    ProductionTree.norm_eq_engine_product (t.specialize a b) T (A:K) (Units.ne_zero A)
      (by simpa only [zpow_ofNat] using hden) hδA hδ (supported_admissible t a b ht) hΔ,
    TLC.Δ_eq_loop' (A:K) (Units.ne_zero A) (by simpa only [zpow_ofNat] using hden) hδA]
  simp only [normalized, Program.eval_mul _ _ A a b hq, Program.eval_inv,
    compile_eval t A a b ht hq hden, hd, htheta, div_eq_mul_inv, mul_assoc]

end Tree

end JonesRec.SkeinUV.AffineNorm
#print axioms JonesRec.SkeinUV.AffineNorm.Program.eval_mul
#print axioms JonesRec.SkeinUV.AffineNorm.Program.thetaArms_eval
#print axioms JonesRec.SkeinUV.AffineNorm.Program.delta_eval

#print axioms JonesRec.SkeinUV.AffineNorm.Tree.compile_eval
#print axioms JonesRec.SkeinUV.AffineNorm.Tree.generic_specialize
#print axioms JonesRec.SkeinUV.AffineNorm.Tree.generic_native_norm

#print axioms JonesRec.SkeinUV.AffineNorm.Tree.supported_admissible
#print axioms JonesRec.SkeinUV.AffineNorm.Tree.normalized_generic_native

#print axioms JonesRec.SkeinUV.AffineNorm.Program.half_arm_decomposition
