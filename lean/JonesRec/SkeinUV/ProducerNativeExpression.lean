import JonesRec.SkeinUV.ProducerSyntax

/-! A transparent arithmetic expression for each native scalar request.
This is used by the finite verifier; neither an oracle value nor an asserted
native-coefficient equality is accepted as evidence. -/
namespace JonesRec.SkeinUV.Producer.NativeExpression
open RationalReplay
noncomputable section
set_option maxHeartbeats 2000000

def power (n : ℤ) : Expr := .monomial (n,0,0)
def qi (n : ℕ) : Expr := AffineExpression.qi (Label.constant n)
def fact : ℕ → Expr
  | 0 => .constant 1
  | n+1 => .mul (fact n) (qi (n+1))
def sign (n : ℕ) : Expr := .pow (.constant (-1)) n
def divide (x y : Expr) : Expr := .mul x (.inv y)
def delta (n : ℕ) : Expr := .mul (sign n) (qi (n+1))

def theta (a b c : ℕ) : Expr :=
  let m := (a+b-c)/2; let n := (b+c-a)/2; let p := (a+c-b)/2
  divide (Expr.prod [sign (m+n+p),fact (m+n+p+1),fact m,fact n,fact p])
    (Expr.prod [fact (m+n),fact (n+p),fact (m+p)])

def tet (a b e c d f : ℕ) : Expr :=
  let low := [(a+d+e)/2,(b+c+e)/2,(a+b+f)/2,(c+d+f)/2]
  let high := [(b+d+e+f)/2,(a+c+e+f)/2,(a+b+c+d)/2]
  let lo := low.foldl max 0
  let hi := high.foldl min ((a+b+c+d)/2)
  let pref := Expr.prod ((high.map fun h => Expr.prod (low.map fun l => fact (h-l))))
  let invs := Expr.prod ([a,b,c,d,e,f].map fun v => .inv (fact v))
  let terms := (List.range (hi+1-lo)).map fun offset =>
    let k := lo+offset
    .mul (.mul (.mul (sign k) (fact (k+1)))
      (Expr.prod (low.map fun l => .inv (fact (k-l)))))
      (Expr.prod (high.map fun h => .inv (fact (h-k))))
  .mul (.mul pref invs) (Expr.sum terms)

def recouple (a b i c d j : ℕ) : Expr :=
  if Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j then
    divide (.mul (tet a d i c b j) (delta j)) (.mul (theta a d j) (theta b c j))
  else .constant 0

def twist (a b c : ℕ) (pos : Bool) : Expr :=
  let e : ℤ := ((c*(c+2):ℕ):ℤ)-((a*(a+2):ℕ):ℤ)-((b*(b+2):ℕ):ℤ)
  .mul (sign ((a+b-c)/2)) (power (if pos then e/2 else -(e/2)))

def treeProduct : TLC.BinaryFusionTree → Expr
  | .leaf _ => .constant 1
  | .join z l r => .mul (.mul (treeProduct l) (treeProduct r))
      (divide (theta l.colour r.colour z) (delta z))

def norm (a root : ℕ) (colors state : List ℕ) (p n : ℕ) : Expr :=
  match ProductionTree.decode colors state p n with
  | none => .constant 0
  | some t => .mul (treeProduct t.tree) (divide (delta root) (theta a a root))

def query (a root : ℕ) : Syntax.Query ℕ → Expr
  | .recouple x b i c d j => recouple x b i c d j
  | .twist x b c sign => twist x b c sign
  | .delta x => delta x
  | .norm colors state p n => norm a root colors state p n
  | .eigen x => .neg (.add (power (2*x+2)) (power (-(2*x+2:ℤ))))
  | .frame f => (Expr.neg (power 3)).zpow f

variable {K : Type*} [Field K]

theorem eval_power (f : ℚ →+* K) (A u v : Kˣ) (n : ℤ) :
    (power n).eval (evalPoly f A u v)=(A:K)^n := by
  simpa [power,AffineExpression.power,Label.power,Label.constant,Units.val_zpow_eq_zpow_val] using
    AffineExpression.eval_power f A u v (Label.constant n)

theorem eval_qi (f : ℚ →+* K) (A u v : Kˣ) (n : ℕ) :
    (qi n).eval (evalPoly f A u v)=Engine.qint (A:K) n := by
  rw [qi,AffineExpression.eval_qi]
  simp [genericQi,Label.power,Label.constant,Label.add,Engine.qint,
    Units.val_zpow_eq_zpow_val,zpow_ofNat]
  simp only [two_mul]

theorem eval_fact (f : ℚ →+* K) (A u v : Kˣ) (n : ℕ) :
    (fact n).eval (evalPoly f A u v)=Engine.qfact (A:K) n := by
  induction n with
  | zero => simp [fact,Engine.qfact,AffineExpression.eval_constant]
  | succ n ih => simp only [fact,Expr.eval,ih,eval_qi,Engine.qfact]

theorem eval_sign (f : ℚ →+* K) (A u v : Kˣ) (n : ℕ) :
    (sign n).eval (evalPoly f A u v)=(-1:K)^n := by
  change ((Expr.constant (-1)).eval (evalPoly f A u v))^n=_
  rw [AffineExpression.eval_constant]
  simp

theorem eval_delta (f : ℚ →+* K) (A u v : Kˣ) (n : ℕ) :
    (delta n).eval (evalPoly f A u v)=Engine.loop (A:K) n := by
  simp only [delta,Expr.eval,eval_sign,eval_qi,Engine.loop]

theorem eval_theta (f : ℚ →+* K) (A u v : Kˣ) (a b c : ℕ) :
    (theta a b c).eval (evalPoly f A u v)=Engine.theta (A:K) a b c := by
  simp [theta,divide,Expr.eval,Expr.eval_prod,eval_sign,eval_fact,Engine.theta,div_eq_mul_inv,mul_assoc]

theorem eval_tet (f : ℚ →+* K) (A u v : Kˣ) (a b e c d j : ℕ) :
    (tet a b e c d j).eval (evalPoly f A u v)=Engine.tet (A:K) a b e c d j := by
  simp [tet,Expr.eval_prod,Expr.eval_sum,List.map_map,Function.comp_def,Expr.eval,
    eval_sign,eval_fact,Engine.tet]

theorem eval_recouple (f : ℚ →+* K) (A u v : Kˣ) (a b i c d j : ℕ) :
    (recouple a b i c d j).eval (evalPoly f A u v)=Engine.recouple (A:K) a b i c d j := by
  simp only [recouple,Engine.recouple]
  split <;> simp [divide,Expr.eval,eval_tet,eval_delta,eval_theta,AffineExpression.eval_constant,div_eq_mul_inv]

theorem eval_twist (f : ℚ →+* K) (A u v : Kˣ) (a b c : ℕ) (pos : Bool) :
    (twist a b c pos).eval (evalPoly f A u v)=Engine.twist (A:K) a b c pos := by
  simp only [twist,Expr.eval,eval_sign,eval_power,Engine.twist]

theorem eval_treeProduct (f : ℚ →+* K) (A u v : Kˣ) (t : TLC.BinaryFusionTree) :
    (treeProduct t).eval (evalPoly f A u v)=ProductionTree.product (Engine.theta (A:K)) (Engine.loop (A:K)) t := by
  induction t with
  | leaf n => simp [treeProduct,ProductionTree.product,AffineExpression.eval_constant]
  | join z l r il ir =>
    simp only [treeProduct,Expr.eval,divide,eval_theta,eval_delta,il,ir,ProductionTree.product,div_eq_mul_inv]

theorem eval_query (f : ℚ →+* K) (A u v : Kˣ) (a root : ℕ) (q : Syntax.Query ℕ) :
    (query a root q).eval (evalPoly f A u v)=q.value (nativeScalars (A:K) a root) := by
  cases q with
  | recouple x b i c d j => exact eval_recouple f A u v x b i c d j
  | twist x b c sign => exact eval_twist f A u v x b c sign
  | delta x => exact eval_delta f A u v x
  | norm colors state p n =>
    cases hd : ProductionTree.decode colors state p n <;>
      simp [query,norm,Syntax.Query.value,nativeScalars,hd,Expr.eval,eval_treeProduct,
        ProductionTree.FusedState.product_tree,eval_delta,eval_theta,divide,
        AffineExpression.eval_constant,div_eq_mul_inv]
  | eigen x => simp [query,Expr.eval,eval_power,Syntax.Query.value,nativeScalars,Engine.casimir]
  | frame z =>
    simp [query,Expr.eval_zpow,Expr.eval,eval_power,Syntax.Query.value,nativeScalars]
    norm_cast

end
end JonesRec.SkeinUV.Producer.NativeExpression
#print axioms JonesRec.SkeinUV.Producer.NativeExpression.eval_query
