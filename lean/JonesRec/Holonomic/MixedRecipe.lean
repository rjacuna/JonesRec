import JonesRec.Holonomic.FactorialRecipe
import JonesRec.Holonomic.PhasedFactorialRecipe

/-! Explicit mixed factorial recipes closed under product. Polynomial,
geometric and quadratic factors are combined constructively; numerator and
reciprocal factors are concatenated, including their zero support walls. -/
namespace JonesRec.Holonomic.MixedRecipe
open QSeries
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

structure Data (K : Type*) [Field K] (r : ℕ) where
  prefactor : MvPolynomial (Fin r) K
  bases : Fin r → K
  phase : QuadraticIndex r
  numerator : List (AffineIndex r)
  reciprocal : List (AffineIndex r)

def value (v : K) (D : Data K r) (n : Index r) : K :=
  MvPolynomial.eval (fun j => v^(n j)) D.prefactor *
    GeometricFactor.value D.bases n * QuadraticIndex.phase v D.phase n *
    (D.numerator.map fun a => factorialZ v (a.eval n)).prod *
    (D.reciprocal.map fun a => rf v (a.eval n)).prod

def compiled (v : K) (D : Data K r) : Seq r K :=
  MixedFactorialRelation.source v D.prefactor D.bases D.phase
    Finset.univ (fun j : Fin D.numerator.length => D.numerator[j.val])
    Finset.univ (fun j : Fin D.reciprocal.length => D.reciprocal[j.val])

theorem compiled_eq_value (v : K) (D : Data K r) (n : Index r) :
    compiled v D n = value v D n := by
  simp only [compiled, MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, PhaseReciprocalProduct.source,
    ReciprocalProduct.source, NumeratorFactorialProduct.source]
  rw [Fin.prod_univ_fun_getElem D.numerator (fun a => factorialZ v (a.eval n)),
    Fin.prod_univ_fun_getElem D.reciprocal (fun a => rf v (a.eval n))]
  simp only [value]
  ring

def phaseAdd (g h : QuadraticIndex r) : QuadraticIndex r :=
  ⟨FactorialRecipe.add g.affine h.affine, fun i j => g.matrix i j+h.matrix i j⟩

theorem phaseAdd_eval (g h : QuadraticIndex r) (n : Index r) :
    (phaseAdd g h).eval n = g.eval n+h.eval n := by
  simp only [phaseAdd, QuadraticIndex.eval, FactorialRecipe.add_eval,
    QuadraticIndex.bilinear, add_mul, Finset.sum_add_distrib]
  ring

def mul (D E : Data K r) : Data K r :=
  ⟨D.prefactor*E.prefactor, fun i => D.bases i*E.bases i,
    phaseAdd D.phase E.phase, D.numerator++E.numerator, D.reciprocal++E.reciprocal⟩

theorem mul_value (v : K) (hv : v ≠ 0) (D E : Data K r) (n : Index r) :
    value v (mul D E) n = value v D n * value v E n := by
  simp only [value, mul, MvPolynomial.eval_mul, QuadraticIndex.phase,
    phaseAdd_eval, zpow_add₀ hv, GeometricFactor.value, mul_zpow,
    Finset.prod_mul_distrib, List.map_append, List.prod_append]
  ring

/-- Product closure for actual compiler inputs, without any representation
or q-holonomicity premise about either factor. -/
theorem mul_compiled (v : K) (hv : v ≠ 0) (D E : Data K r) (n : Index r) :
    compiled v (mul D E) n = compiled v D n * compiled v E n := by
  simp only [compiled_eq_value, mul_value v hv]

theorem mul_bases_nonzero (D E : Data K r)
    (hD : ∀ i, D.bases i ≠ 0) (hE : ∀ i, E.bases i ≠ 0) (i : Fin r) :
    (mul D E).bases i ≠ 0 := mul_ne_zero (hD i) (hE i)

def fromFactorial (D : FactorialRecipe.Data r) : Data K r :=
  ⟨MvPolynomial.C ((-1 : K)^D.sign.constant),
    fun i => (-1 : K)^D.sign.coeff i, FactorialRecipe.zeroPhase r,
    D.numerator, D.reciprocal⟩

theorem fromFactorial_compiled (v : K) (D : FactorialRecipe.Data r) (n : Index r) :
    compiled v (fromFactorial D) n = FactorialRecipe.compiled v D n := rfl

theorem fromFactorial_bases_nonzero (D : FactorialRecipe.Data r) (i : Fin r) :
    (fromFactorial (K := K) D).bases i ≠ 0 := zpow_ne_zero _ (by simp)

def fromPhased (A : K) (D : FactorialRecipe.Data r) (g : QuadraticIndex r) : Data K r :=
  ⟨MvPolynomial.C ((-1 : K)^D.sign.constant * A^g.affine.constant),
    fun i => (-1 : K)^D.sign.coeff i * A^g.affine.coeff i,
    PhasedFactorialRecipe.halfQuadratic g, D.numerator, D.reciprocal⟩

theorem fromPhased_compiled (A : K) (D : FactorialRecipe.Data r)
    (g : QuadraticIndex r) (n : Index r) :
    compiled (A^2) (fromPhased A D g) n = PhasedFactorialRecipe.compiled A D g n := rfl

theorem fromPhased_value (A : K) (hA : A ≠ 0) (D : FactorialRecipe.Data r)
    (g : QuadraticIndex r) (hg : ∀ i j, 2 ∣ g.matrix i j) (n : Index r) :
    compiled (A^2) (fromPhased A D g) n = FactorialRecipe.value (A^2) D n * A^(g.eval n) :=
  PhasedFactorialRecipe.compiled_eq A hA D g hg n

theorem fromPhased_bases_nonzero (A : K) (hA : A ≠ 0)
    (D : FactorialRecipe.Data r) (g : QuadraticIndex r) (i : Fin r) :
    (fromPhased A D g).bases i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (by simp)) (zpow_ne_zero _ hA)

def one : Data K r :=
  ⟨MvPolynomial.C 1, fun _ => 1, FactorialRecipe.zeroPhase r, [], []⟩

theorem one_compiled (v : K) (n : Index r) : compiled v (one : Data K r) n = 1 := by
  rw [compiled_eq_value]
  simp [value, one, GeometricFactor.value, QuadraticIndex.phase]

def product (D : List (Data K r)) : Data K r := D.foldr mul one

theorem product_compiled (v : K) (hv : v ≠ 0) (D : List (Data K r)) (n : Index r) :
    compiled v (product D) n = (D.map fun d => compiled v d n).prod := by
  induction D with
  | nil => exact one_compiled v n
  | cons d ds ih =>
    change compiled v (mul d (product ds)) n =
      compiled v d n * (ds.map fun d => compiled v d n).prod
    rw [mul_compiled v hv, ih]

theorem product_bases_nonzero (D : List (Data K r))
    (hD : ∀ d ∈ D, ∀ i, d.bases i ≠ 0) (i : Fin r) :
    (product D).bases i ≠ 0 := by
  induction D with
  | nil => simp [product, one]
  | cons d ds ih =>
    change d.bases i * (product ds).bases i ≠ 0
    exact mul_ne_zero (hD d (by simp) i) (ih (fun e he => hD e (by simp [he])))

def substitute {s : ℕ} (v : K) (D : Data K r)
    (b : Fin r → AffineIndex s) : Data K s :=
  ⟨MixedSourceSubstitution.prefactor v D.prefactor D.bases b,
    MixedSourceSubstitution.adjustedBases v D.prefactor D.bases b,
    D.phase.substitute b, D.numerator.map (fun a => a.substitute b),
    D.reciprocal.map (fun a => a.substitute b)⟩

theorem substitute_compiled {s : ℕ} (v : K) (hv : v ≠ 0) (D : Data K r)
    (hu : ∀ i, D.bases i ≠ 0) (b : Fin r → AffineIndex s) (n : Index s) :
    compiled v (substitute v D b) n = compiled v D (fun i => (b i).eval n) := by
  simp only [compiled_eq_value, value, substitute, List.map_map, Function.comp_def,
    AffineIndex.substitute_eval, QuadraticIndex.phase, QuadraticIndex.substitute_eval,
    MixedSourceSubstitution.prefactor, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    AffinePolynomialSubstitution.polynomial_eval v hv,
    MixedSourceSubstitution.geometric_substitute D.bases hu,
    MixedSourceSubstitution.geometric_adjusted v hv]
  have hcancel : v ^ (∑ j, (AffinePolynomialSubstitution.clearingExponent D.prefactor b j : ℤ)*n j) *
      v ^ (-(∑ j, (AffinePolynomialSubstitution.clearingExponent D.prefactor b j : ℤ)*n j)) = 1 := by
    rw [← zpow_add₀ hv, add_neg_cancel, zpow_zero]
  linear_combination
    MixedSourceSubstitution.constant D.bases b *
      MvPolynomial.eval (fun i => v^((b i).eval n)) D.prefactor *
      GeometricFactor.value (MixedSourceSubstitution.bases D.bases b) n *
      v ^ D.phase.eval (fun i => (b i).eval n) *
      (D.numerator.map fun a => factorialZ v (a.eval (fun i => (b i).eval n))).prod *
      (D.reciprocal.map fun a => rf v (a.eval (fun i => (b i).eval n))).prod * hcancel

theorem substitute_bases_nonzero {s : ℕ} (v : K) (hv : v ≠ 0) (D : Data K r)
    (hu : ∀ i, D.bases i ≠ 0) (b : Fin r → AffineIndex s) (i : Fin s) :
    (substitute v D b).bases i ≠ 0 :=
  MixedSourceSubstitution.adjustedBases_ne_zero v hv D.prefactor D.bases hu b i

end
end JonesRec.Holonomic.MixedRecipe

#print axioms JonesRec.Holonomic.MixedRecipe.mul_compiled

#print axioms JonesRec.Holonomic.MixedRecipe.substitute_compiled
