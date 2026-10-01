import JonesRec.Holonomic.FactorialRecipe
import JonesRec.Holonomic.MixedSourceSubstitution

/-! Compile A-valued quadratic phases together with factorials at A².
Linear A powers are geometric bases; the quadratic coefficients must be
even, as obtained after one further residue refinement. -/
namespace JonesRec.Holonomic.PhasedFactorialRecipe
open FactorialRecipe
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def halfQuadratic (g : QuadraticIndex r) : QuadraticIndex r :=
  ⟨constant 0,fun i j => g.matrix i j / 2⟩

theorem split_eval (g : QuadraticIndex r) (hg : ∀ i j, 2 ∣ g.matrix i j) (x : Index r) :
    g.eval x = g.affine.eval x + 2*(halfQuadratic g).eval x := by
  simp only [QuadraticIndex.eval, halfQuadratic, constant_eval, zero_add]
  congr 1
  simp only [QuadraticIndex.bilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := Int.mul_ediv_cancel' (hg i j)
  rw [show 2 * (g.matrix i j / 2 * x i * x j) =
    (2 * (g.matrix i j / 2)) * x i * x j by ring, h]

theorem affine_geometric (A : K) (hA : A ≠ 0) (a : AffineIndex r) (x : Index r) :
    A^(a.eval x) = A^a.constant * GeometricFactor.value (fun i => A^a.coeff i) x := by
  simp only [AffineIndex.eval, AffineIndex.linear, zpow_add₀ hA,
    MixedSourceSubstitution.zpow_sum A hA, zpow_mul, GeometricFactor.value]

def compiled (A : K) (D : Data r) (g : QuadraticIndex r) : Seq r K :=
  MixedFactorialRelation.source (A^2)
    (MvPolynomial.C ((-1 : K)^D.sign.constant * A^g.affine.constant))
    (fun i => (-1 : K)^D.sign.coeff i * A^g.affine.coeff i) (halfQuadratic g)
    Finset.univ (fun i : Fin D.numerator.length => D.numerator[i.val])
    Finset.univ (fun i : Fin D.reciprocal.length => D.reciprocal[i.val])

theorem compiled_eq (A : K) (hA : A ≠ 0) (D : Data r) (g : QuadraticIndex r)
    (hg : ∀ i j, 2 ∣ g.matrix i j) (x : Index r) :
    compiled A D g x = FactorialRecipe.value (A^2) D x * A^(g.eval x) := by
  have hp : (A^2)^((halfQuadratic g).eval x) = A^(2*(halfQuadratic g).eval x) := by
    rw [← zpow_natCast A 2, ← zpow_mul]
    rfl
  have hm : GeometricFactor.value (fun i => (-1 : K)^D.sign.coeff i * A^g.affine.coeff i) x =
      GeometricFactor.value (fun i => (-1 : K)^D.sign.coeff i) x *
      GeometricFactor.value (fun i => A^g.affine.coeff i) x := by
    simp only [GeometricFactor.value, mul_zpow, Finset.prod_mul_distrib]
  simp only [compiled, MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, PhaseReciprocalProduct.source, QuadraticIndex.phase,
    MvPolynomial.eval_C, ReciprocalProduct.source, NumeratorFactorialProduct.source]
  rw [Fin.prod_univ_fun_getElem D.reciprocal (fun a => QSeries.rf (A^2) (a.eval x)),
    Fin.prod_univ_fun_getElem D.numerator (fun a => factorialZ (A^2) (a.eval x))]
  rw [hm, hp, FactorialRecipe.value, sign_geometric, split_eval g hg,
    zpow_add₀ hA, affine_geometric A hA]
  ring

#print axioms compiled_eq
end
end JonesRec.Holonomic.PhasedFactorialRecipe
