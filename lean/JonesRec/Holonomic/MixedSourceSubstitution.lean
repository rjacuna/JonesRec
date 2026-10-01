import JonesRec.Holonomic.AffinePolynomialSubstitution

namespace JonesRec.Holonomic.MixedSourceSubstitution
open MvPolynomial
variable {K α β : Type*} [Field K] [DecidableEq α] {r s : ℕ}

lemma zpow_sum (u : K) (hu : u ≠ 0) {ι : Type*} (I : Finset ι) (f : ι → ℤ) :
    u ^ (∑ i ∈ I, f i) = ∏ i ∈ I, u ^ f i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hu, ih]

noncomputable def constant (u : Fin r → K) (b : Fin r → AffineIndex s) :=
  ∏ i, u i ^ (b i).constant
noncomputable def bases (u : Fin r → K) (b : Fin r → AffineIndex s) (j : Fin s) :=
  ∏ i, u i ^ (b i).coeff j

theorem geometric_substitute (u : Fin r → K) (hu : ∀ i, u i ≠ 0)
    (b : Fin r → AffineIndex s) (n : Index s) :
    GeometricFactor.value u (fun i => (b i).eval n) =
      constant u b * GeometricFactor.value (bases u b) n := by
  simp only [GeometricFactor.value, AffineIndex.eval, AffineIndex.linear,
    zpow_add₀ (hu _), zpow_sum _ (hu _), zpow_mul, Finset.prod_mul_distrib,
    constant, bases, ← Finset.prod_zpow]
  congr 1
  exact Finset.prod_comm

noncomputable def adjustedBases (v : K) (p : MvPolynomial (Fin r) K)
    (u : Fin r → K) (b : Fin r → AffineIndex s) (j : Fin s) :=
  bases u b j * v ^ (-(AffinePolynomialSubstitution.clearingExponent p b j : ℤ))

theorem adjustedBases_ne_zero (v : K) (hv : v ≠ 0) (p : MvPolynomial (Fin r) K)
    (u : Fin r → K) (hu : ∀ i, u i ≠ 0) (b : Fin r → AffineIndex s) (j : Fin s) :
    adjustedBases v p u b j ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hu i))) (zpow_ne_zero _ hv)

theorem geometric_adjusted (v : K) (hv : v ≠ 0) (p : MvPolynomial (Fin r) K)
    (u : Fin r → K) (b : Fin r → AffineIndex s) (n : Index s) :
    GeometricFactor.value (adjustedBases v p u b) n =
      GeometricFactor.value (bases u b) n *
        v ^ (-(∑ j, (AffinePolynomialSubstitution.clearingExponent p b j : ℤ)*n j)) := by
  simp only [GeometricFactor.value, adjustedBases, mul_zpow, ← zpow_mul,
    Finset.prod_mul_distrib, neg_mul, ← Finset.sum_neg_distrib, zpow_sum v hv]

noncomputable def prefactor (v : K) (p : MvPolynomial (Fin r) K)
    (u : Fin r → K) (b : Fin r → AffineIndex s) : MvPolynomial (Fin s) K :=
  C (constant u b) * AffinePolynomialSubstitution.polynomial v p b

/-- Full mixed-source grammar is closed under arbitrary affine substitutions.
Negative Laurent exponents introduced in the polynomial prefactor are
absorbed into nonzero geometric bases. No support boundaries are changed. -/
theorem source_substitute (v : K) (hv : v ≠ 0)
    (p : MvPolynomial (Fin r) K) (u : Fin r → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex r) (I : Finset α) (a : α → AffineIndex r)
    (J : Finset β) (a' : β → AffineIndex r)
    (b : Fin r → AffineIndex s) (n : Index s) :
    MixedFactorialRelation.source v p u g I a J a' (fun i => (b i).eval n) =
      MixedFactorialRelation.source v (prefactor v p u b) (adjustedBases v p u b)
        (g.substitute b) I (fun t => (a t).substitute b) J (fun t => (a' t).substitute b) n := by
  simp only [MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, PhaseReciprocalProduct.source,
    ReciprocalProduct.source, NumeratorFactorialProduct.source, QuadraticIndex.phase,
    QuadraticIndex.substitute_eval, AffineIndex.substitute_eval, prefactor,
    eval_mul, eval_C, AffinePolynomialSubstitution.polynomial_eval v hv,
    geometric_substitute u hu, geometric_adjusted v hv]
  have hcancel : v ^ (∑ j, (AffinePolynomialSubstitution.clearingExponent p b j : ℤ)*n j) *
      v ^ (-(∑ j, (AffinePolynomialSubstitution.clearingExponent p b j : ℤ)*n j)) = 1 := by
    rw [← zpow_add₀ hv, add_neg_cancel, zpow_zero]
  linear_combination
    -(constant u b * eval (fun i => v ^ (b i).eval n) p * GeometricFactor.value (bases u b) n *
      v ^ g.eval (fun i => (b i).eval n) *
      (∏ t ∈ J, QSeries.rf v ((a' t).eval (fun i => (b i).eval n))) *
      (∏ t ∈ I, factorialZ v ((a t).eval (fun i => (b i).eval n)))) * hcancel

end JonesRec.Holonomic.MixedSourceSubstitution
#print axioms JonesRec.Holonomic.MixedSourceSubstitution.source_substitute
