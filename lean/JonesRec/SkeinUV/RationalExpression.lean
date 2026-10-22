import JonesRec.SkeinUV.RationalReplay

namespace JonesRec.SkeinUV.RationalReplay
noncomputable section

inductive Expr where
  | constant (q : ℚ)
  | monomial (k : Key)
  | add (x y : Expr)
  | mul (x y : Expr)
  | inv (x : Expr)
  | neg (x : Expr)
  | pow (x : Expr) (n : ℕ)
  deriving DecidableEq

def Expr.compile : Expr → Fraction
  | .constant q => .constant q
  | .monomial k => .monomial k
  | .add x y => x.compile.add y.compile
  | .mul x y => x.compile.mul y.compile
  | .inv x => x.compile.inv
  | .neg x => x.compile.neg
  | .pow x n => ⟨x.compile.numerator^n,x.compile.denominator^n⟩

variable {K : Type*} [Field K]

def Expr.eval (f : Poly →+* K) : Expr → K
  | .constant q => f (AddMonoidAlgebra.single 0 q)
  | .monomial k => f (AddMonoidAlgebra.single k 1)
  | .add x y => x.eval f+y.eval f
  | .mul x y => x.eval f*y.eval f
  | .inv x => (x.eval f)⁻¹
  | .neg x => -x.eval f
  | .pow x n => (x.eval f)^n

/-- Every division actually performed by the expression has a regular
specialization. These finite obligations are generated from the expression. -/
def Expr.Regular (f : Poly →+* K) : Expr → Prop
  | .constant _ | .monomial _ => True
  | .add x y | .mul x y => x.Regular f ∧ y.Regular f
  | .inv x => x.Regular f ∧ x.eval f≠0
  | .neg x | .pow x _ => x.Regular f

theorem Expr.compile_regular (e : Expr) (f : Poly →+* K) (h : e.Regular f) :
    e.compile.regular f ∧ e.compile.eval f=e.eval f := by
  induction e with
  | constant q => simp [Expr.compile,Expr.eval,Fraction.constant,Fraction.regular,Fraction.eval]
  | monomial k => simp [Expr.compile,Expr.eval,Fraction.monomial,Fraction.regular,Fraction.eval]
  | add x y ix iy =>
    obtain ⟨hx,ex⟩ := ix h.1
    obtain ⟨hy,ey⟩ := iy h.2
    exact ⟨by simpa [Expr.compile,Fraction.regular,Fraction.add] using mul_ne_zero hx hy,
      by simpa only [Expr.compile,Expr.eval,ex,ey] using eval_add x.compile y.compile f hx hy⟩
  | mul x y ix iy =>
    obtain ⟨hx,ex⟩ := ix h.1
    obtain ⟨hy,ey⟩ := iy h.2
    exact ⟨by simpa [Expr.compile,Fraction.regular,Fraction.mul] using mul_ne_zero hx hy,
      by simpa only [Expr.compile,Expr.eval,ex,ey] using eval_mul x.compile y.compile f⟩
  | inv x ix =>
    obtain ⟨hx,ex⟩ := ix h.1
    have hn : f x.compile.numerator≠0 := by
      intro hz
      have : x.compile.eval f=0 := by simp [Fraction.eval,hz]
      exact h.2 (ex.symm.trans this)
    exact ⟨hn,by simpa only [Expr.compile,Expr.eval,ex] using eval_inv x.compile f⟩
  | neg x ix =>
    obtain ⟨hx,ex⟩ := ix h
    exact ⟨hx,by simpa only [Expr.compile,Expr.eval,ex] using eval_neg x.compile f⟩
  | pow x n ix =>
    obtain ⟨hx,ex⟩ := ix h
    refine ⟨by simpa [Expr.compile,Fraction.regular] using pow_ne_zero n hx,?_⟩
    simp only [Expr.compile,Fraction.eval,map_pow,Expr.eval,← div_pow]
    exact congrArg (fun v => v^n) ex

def Expr.zpow (x : Expr) (n : ℤ) : Expr :=
  if 0≤n then x.pow n.toNat else (x.pow n.natAbs).inv

theorem Expr.eval_zpow (x : Expr) (f : Poly →+* K) (n : ℤ) :
    (x.zpow n).eval f=(x.eval f)^n := by
  by_cases hn : 0≤n
  · simp [Expr.zpow,hn,Expr.eval,← zpow_natCast,Int.toNat_of_nonneg hn]
  · have he : n= -(n.natAbs:ℤ) := by omega
    simp only [Expr.zpow,if_neg hn,Expr.eval]
    conv_rhs => rw [he,zpow_neg,zpow_natCast]

def Expr.prod (xs : List Expr) : Expr := xs.foldr Expr.mul (.constant 1)
def Expr.sum (xs : List Expr) : Expr := xs.foldr Expr.add (.constant 0)

theorem Expr.eval_prod (xs : List Expr) (f : Poly →+* K) :
    (Expr.prod xs).eval f=(xs.map (Expr.eval f)).prod := by
  induction xs with
  | nil => change f (1:Poly)=1; exact map_one f
  | cons x xs ih => simpa [Expr.prod,Expr.eval] using congrArg (fun y => x.eval f*y) ih

theorem Expr.eval_sum (xs : List Expr) (f : Poly →+* K) :
    (Expr.sum xs).eval f=(xs.map (Expr.eval f)).sum := by
  induction xs with
  | nil => simp [Expr.sum,Expr.eval]
  | cons x xs ih => simpa [Expr.sum,Expr.eval] using congrArg (fun y => x.eval f+y) ih

/-- A reported canonical rational function is linked to a whole expression,
not merely to a numerical sample. -/
theorem Expr.report_sound (e : Expr) (reported : Fraction) (f : Poly →+* K)
    (h : reported.equivalent e.compile) (hr : reported.regular f) (he : e.Regular f) :
    reported.eval f=e.eval f := by
  obtain ⟨hc,hv⟩ := e.compile_regular f he
  exact (equivalent_eval reported e.compile f h hr hc).trans hv

end
end JonesRec.SkeinUV.RationalReplay
#print axioms JonesRec.SkeinUV.RationalReplay.Expr.report_sound
