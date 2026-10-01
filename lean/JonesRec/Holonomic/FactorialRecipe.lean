import JonesRec.Holonomic.MixedFactorialRelation
import JonesRec.Holonomic.PlatMixedFactors

/-! Explicit finite recipes for signed factorial products. These recipes
construct the input data of MixedFactorialRelation.source. -/
namespace JonesRec.Holonomic.FactorialRecipe
open QSeries
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def add (a b : AffineIndex r) : AffineIndex r :=
  ⟨a.constant+b.constant, fun i => a.coeff i+b.coeff i⟩
def constant (c : ℤ) : AffineIndex r := ⟨c,fun _=>0⟩

@[simp] theorem add_eval (a b : AffineIndex r) (n : Index r) :
    (add a b).eval n = a.eval n+b.eval n := by
  simp [add, AffineIndex.eval, AffineIndex.linear, add_mul, Finset.sum_add_distrib]
  ring
@[simp] theorem constant_eval (c : ℤ) (n : Index r) : (constant c).eval n = c := by
  simp [constant, AffineIndex.eval, AffineIndex.linear]

structure Data (r : ℕ) where
  sign : AffineIndex r
  numerator : List (AffineIndex r)
  reciprocal : List (AffineIndex r)

def value (v : K) (D : Data r) (n : Index r) : K :=
  (-1 : K)^(D.sign.eval n) *
    (D.numerator.map fun a => factorialZ v (a.eval n)).prod *
    (D.reciprocal.map fun a => rf v (a.eval n)).prod

def zeroPhase (r : ℕ) : QuadraticIndex r := ⟨constant 0, fun _ _ => 0⟩

@[simp] theorem zeroPhase_eval (n : Index r) : (zeroPhase r).eval n = 0 := by
  simp [zeroPhase, QuadraticIndex.eval, QuadraticIndex.bilinear]

theorem sign_geometric (a : AffineIndex r) (n : Index r) :
    (-1 : K)^(a.eval n) = (-1 : K)^a.constant *
      GeometricFactor.value (fun i => (-1 : K)^(a.coeff i)) n := by
  have hp (S : Finset (Fin r)) :
      (-1 : K)^(∑ i ∈ S, a.coeff i*n i) = ∏ i ∈ S, ((-1 : K)^a.coeff i)^n i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi]
      rw [zpow_add₀ (by simp), ih, zpow_mul]
  simp only [AffineIndex.eval, AffineIndex.linear, zpow_add₀ (by simp : (-1 : K) ≠ 0),
    hp, GeometricFactor.value]

/-- The recipe supplies every argument of the general mixed compiler.
There is no assumed representation witness. -/
def compiled (v : K) (D : Data r) : Seq r K :=
  MixedFactorialRelation.source v (MvPolynomial.C ((-1 : K)^D.sign.constant))
    (fun i => (-1 : K)^D.sign.coeff i) (zeroPhase r)
    Finset.univ (fun i : Fin D.numerator.length => D.numerator[i.val])
    Finset.univ (fun i : Fin D.reciprocal.length => D.reciprocal[i.val])

theorem compiled_eq_value (v : K) (D : Data r) (n : Index r) :
    compiled v D n = value v D n := by
  simp only [compiled, MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, PhaseReciprocalProduct.source, QuadraticIndex.phase,
    zeroPhase_eval, zpow_zero, one_mul, MvPolynomial.eval_C,
    ReciprocalProduct.source, NumeratorFactorialProduct.source]
  rw [Fin.prod_univ_fun_getElem D.reciprocal (fun a => rf v (a.eval n)),
    Fin.prod_univ_fun_getElem D.numerator (fun a => factorialZ v (a.eval n))]
  rw [value, sign_geometric]
  ring

def mul (D E : Data r) : Data r :=
  ⟨add D.sign E.sign, D.numerator++E.numerator, D.reciprocal++E.reciprocal⟩

theorem mul_value (v : K) (D E : Data r) (n : Index r) :
    value v (mul D E) n = value v D n * value v E n := by
  simp only [value, mul, add_eval, zpow_add₀ (by simp : (-1 : K) ≠ 0),
    List.map_append, List.prod_append]
  ring

def one : Data r := ⟨constant 0,[],[]⟩
def product (D : List (Data r)) : Data r := D.foldr mul one

theorem product_value (v : K) (D : List (Data r)) (n : Index r) :
    value v (product D) n = (D.map fun d => value v d n).prod := by
  induction D with
  | nil => simp [product, one, value]
  | cons d D ih =>
    simp only [product, List.foldr_cons, List.map_cons, List.prod_cons, mul_value]
    exact congrArg (value v d n * ·) ih

theorem product_compiled (v : K) (D : List (Data r)) (n : Index r) :
    compiled v (product D) n = (D.map fun d => compiled v d n).prod := by
  simp only [compiled_eq_value, product_value]

/-- Numerator and reciprocal atom lists for the actual theta formula. -/
def theta (m n p : AffineIndex r) : Data r :=
  let s := add (add m n) p
  ⟨s, [add s (constant 1),m,n,p], [add m n,add n p,add m p]⟩

def thetaInv (m n p : AffineIndex r) : Data r :=
  let s := add (add m n) p
  ⟨s, [add m n,add n p,add m p], [add s (constant 1),m,n,p]⟩

def loop (m : AffineIndex r) : Data r := ⟨m,[add m (constant 1)],[m]⟩
def loopInv (m : AffineIndex r) : Data r := ⟨m,[m],[add m (constant 1)]⟩

theorem theta_compiled (A : K) (m n p : AffineIndex r) (x : Index r) :
    compiled (A^2) (theta m n p) x = PlatMixedFactors.thetaZ A (m.eval x) (n.eval x) (p.eval x) := by
  rw [compiled_eq_value]
  simp only [value, theta, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    add_eval, constant_eval, PlatMixedFactors.thetaZ]
  ring

theorem thetaInv_compiled (A : K) (m n p : AffineIndex r) (x : Index r) :
    compiled (A^2) (thetaInv m n p) x = PlatMixedFactors.thetaInvZ A (m.eval x) (n.eval x) (p.eval x) := by
  rw [compiled_eq_value]
  simp only [value, thetaInv, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    add_eval, constant_eval, PlatMixedFactors.thetaInvZ]
  ring

theorem loop_compiled (A : K) (m : AffineIndex r) (x : Index r) :
    compiled (A^2) (loop m) x = PlatMixedFactors.loopZ A (m.eval x) := by
  rw [compiled_eq_value]
  simp [value, loop, PlatMixedFactors.loopZ]

theorem loopInv_compiled (A : K) (m : AffineIndex r) (x : Index r) :
    compiled (A^2) (loopInv m) x = PlatMixedFactors.loopInvZ A (m.eval x) := by
  rw [compiled_eq_value]
  simp [value, loopInv, PlatMixedFactors.loopInvZ]

#print axioms compiled_eq_value
#print axioms theta_compiled
#print axioms thetaInv_compiled
#print axioms mul_value
end
end JonesRec.Holonomic.FactorialRecipe
