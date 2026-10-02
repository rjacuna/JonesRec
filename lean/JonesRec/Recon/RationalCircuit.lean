import JonesRec.Recon.PackedModularCircuit

/-! Rational circuit lowering with explicit source-domain regularity.
Cross multiplication alone does not preserve total-field evaluation at poles. -/
namespace JonesRec.Recon.RationalCircuit

inductive Expr (r : ℕ) where
  | int : ℤ → Expr r
  | var : Fin r → Expr r
  | add : Expr r → Expr r → Expr r
  | mul : Expr r → Expr r → Expr r
  | inv : Expr r → Expr r
  | pow : Expr r → ℕ → Expr r
  deriving Repr

def eval {r : ℕ} {K : Type*} [Field K] (xs : Fin r → K) : Expr r → K
  | .int c => c
  | .var i => xs i
  | .add a b => eval xs a+eval xs b
  | .mul a b => eval xs a*eval xs b
  | .inv a => (eval xs a)⁻¹
  | .pow a n => eval xs a^n

/-- Every inverse is legal at the original expression node. This condition is
stronger than nonvanishing of the final lowered denominator. -/
def Regular {r : ℕ} {K : Type*} [Field K] (xs : Fin r → K) : Expr r → Prop
  | .int _ | .var _ => True
  | .add a b | .mul a b => Regular xs a ∧ Regular xs b
  | .inv a => Regular xs a ∧ eval xs a ≠ 0
  | .pow a _ => Regular xs a

/-- Structural clearing: no cancellation or domain enlargement. -/
def fraction {r : ℕ} : Expr r → PolynomialCircuit.Expr r × PolynomialCircuit.Expr r
  | .int c => (.int c,.int 1)
  | .var i => (.var i,.int 1)
  | .add a b =>
    let x := fraction a; let y := fraction b
    (.add (.mul x.1 y.2) (.mul y.1 x.2),.mul x.2 y.2)
  | .mul a b =>
    let x := fraction a; let y := fraction b
    (.mul x.1 y.1,.mul x.2 y.2)
  | .inv a => let x := fraction a; (x.2,x.1)
  | .pow a n => let x := fraction a; (.pow x.1 n,.pow x.2 n)

theorem fraction_sound {r : ℕ} {K : Type*} [Field K] (xs : Fin r → K)
    (e : Expr r) (h : Regular xs e) :
    eval xs e = PolynomialCircuit.eval xs (fraction e).1 /
      PolynomialCircuit.eval xs (fraction e).2 ∧
    PolynomialCircuit.eval xs (fraction e).2 ≠ 0 := by
  induction e with
  | int c => simp [eval,fraction,PolynomialCircuit.eval]
  | var i => simp [eval,fraction,PolynomialCircuit.eval]
  | add a b ha hb =>
    obtain ⟨ea,da⟩ := ha h.1
    obtain ⟨eb,db⟩ := hb h.2
    simp only [eval,fraction,PolynomialCircuit.eval]
    exact ⟨by rw [ea,eb]; simpa only [mul_comm] using div_add_div (PolynomialCircuit.eval xs (fraction a).1) (PolynomialCircuit.eval xs (fraction b).1) da db,mul_ne_zero da db⟩
  | mul a b ha hb =>
    obtain ⟨ea,da⟩ := ha h.1
    obtain ⟨eb,db⟩ := hb h.2
    simp only [eval,fraction,PolynomialCircuit.eval]
    exact ⟨by rw [ea,eb]; exact div_mul_div_comm _ _ _ _,mul_ne_zero da db⟩
  | inv a ha =>
    obtain ⟨ea,da⟩ := ha h.1
    have na : PolynomialCircuit.eval xs (fraction a).1 ≠ 0 := by
      intro hz
      apply h.2
      rw [ea,hz,zero_div]
    simp only [eval,fraction]
    exact ⟨by rw [ea,inv_div],na⟩
  | pow a n ha =>
    obtain ⟨ea,da⟩ := ha h
    simp only [eval,fraction,PolynomialCircuit.eval]
    exact ⟨by rw [ea,div_pow],pow_ne_zero n da⟩

/-- Polynomial difference of the cross products. -/
def cross {r : ℕ} (a b : Expr r) : PolynomialCircuit.Expr r :=
  .add (.mul (fraction a).1 (fraction b).2)
    (.mul (.int (-1)) (.mul (fraction b).1 (fraction a).2))

theorem eq_of_cross {r : ℕ} {K : Type*} [Field K] (xs : Fin r → K)
    (a b : Expr r) (ha : Regular xs a) (hb : Regular xs b)
    (h : PolynomialCircuit.eval xs (cross a b) = 0) : eval xs a = eval xs b := by
  obtain ⟨ea,da⟩ := fraction_sound xs a ha
  obtain ⟨eb,db⟩ := fraction_sound xs b hb
  rw [ea,eb]
  apply (div_eq_div_iff da db).2
  simp only [cross,PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

/-- A packed modular proof of the cleared identity yields equality only on the
explicitly regular domain of both original expression trees. -/
theorem eq_of_check {r : ℕ} (a b : Expr r) (L base : ℕ) (ms : List ℕ) (fuel : ℕ)
    (hc : PolynomialCircuit.check (cross a b) L base ms fuel = true)
    {K : Type*} [Field K] (xs : Fin r → K)
    (ha : Regular xs a) (hb : Regular xs b) : eval xs a = eval xs b :=
  eq_of_cross xs a b ha hb (PolynomialCircuit.check_sound _ _ _ _ _ hc xs)

/-- `1/(1/x+1)`: the inner inverse excludes x=0. -/
def singularLeft : Expr 1 := .inv (.add (.inv (.var 0)) (.int 1))
/-- `x/(1+x)`: regular at x=0. -/
def singularRight : Expr 1 := .mul (.var 0) (.inv (.add (.int 1) (.var 0)))

theorem singular_cross {K : Type*} [Field K] (xs : Fin 1 → K) :
    PolynomialCircuit.eval xs (cross singularLeft singularRight) = 0 := by
  simp [cross,singularLeft,singularRight,fraction,PolynomialCircuit.eval]

/-- Identical cleared fractions and nonzero final denominators do not establish
an identity under Lean's total inverse semantics. -/
theorem singular_counterexample :
    let xs : Fin 1 → ℚ := fun _ => 0
    PolynomialCircuit.eval xs (fraction singularLeft).2 ≠ 0 ∧
    PolynomialCircuit.eval xs (fraction singularRight).2 ≠ 0 ∧
    ¬ Regular xs singularLeft ∧ Regular xs singularRight ∧
    eval xs singularLeft = 1 ∧ eval xs singularRight = 0 ∧
    eval xs singularLeft ≠ eval xs singularRight := by
  norm_num [singularLeft,singularRight,fraction,PolynomialCircuit.eval,eval,Regular]

end JonesRec.Recon.RationalCircuit
