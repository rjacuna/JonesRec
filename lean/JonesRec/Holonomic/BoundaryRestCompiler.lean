import JonesRec.Holonomic.BoundaryGuardSource

/-! Compile the exact weight left after selecting a numerator boundary atom.
The remaining guards are numerator/reciprocal pairs. This representation is
closed under the affine substitutions used for residue boundary elimination. -/
namespace JonesRec.Holonomic.BoundaryRestCompiler
open QSeries FactorialRecipe NumeratorProductBoundary
variable {K α β : Type*} [Field K] [DecidableEq α] {r : ℕ}
noncomputable section

def translation (s : Index r) (i : Fin r) : AffineIndex r :=
  ⟨s i, fun j => if i=j then 1 else 0⟩

@[simp] theorem translation_eval (s n : Index r) (i : Fin r) :
    (translation s i).eval n = (n+s) i := by
  simp [translation, AffineIndex.eval, AffineIndex.linear, Pi.add_apply, add_comm]

def guardAffine (T : Finset α) (a : α → AffineIndex r)
    (lower : α → ℤ) (i : α) : AffineIndex r :=
  if i ∈ T then
    add (negate (a i)) (constant (-lower i-1))
  else add (a i) (constant (lower i))

@[simp] theorem guardAffine_eval (T : Finset α) (a : α → AffineIndex r)
    (lower : α → ℤ) (i : α) (n : Index r) :
    (guardAffine T a lower i).eval n = guardArgument T (fun i => (a i).eval n) lower i := by
  by_cases hi : i ∈ T <;> simp [guardAffine, guardArgument, hi] <;> ring

def numeratorArgs (T : Finset α) (a : α → AffineIndex r)
    (lower offset : α → ℤ) : α ⊕ α → AffineIndex r :=
  Sum.elim (fun i => add (a i) (constant (offset i))) (guardAffine T a lower)

def reciprocalArgs (T : Finset α) (a : α → AffineIndex r)
    (lower : α → ℤ) (b : β → AffineIndex r) (s : Index r) : β ⊕ α → AffineIndex r :=
  Sum.elim (fun j => (b j).substitute (translation s)) (guardAffine T a lower)

def compiled (v : K) (p : MvPolynomial (Fin r) K) (u : Fin r → K)
    (g : QuadraticIndex r) (I T : Finset α) (t : α) (a : α → AffineIndex r)
    (J : Finset β) (b : β → AffineIndex r) (lower offset : α → ℤ) (s : Index r) : Seq r K :=
  MixedFactorialRelation.source v
    (MixedSourceSubstitution.prefactor v p u (translation s))
    (MixedSourceSubstitution.adjustedBases v p u (translation s))
    (g.substitute (translation s))
    ((I.erase t).disjSum (I.erase t)) (numeratorArgs T a lower offset)
    (J.disjSum (I.erase t)) (reciprocalArgs T a lower b s)

/-- Exact compiler identity, including the support walls. The full shifted
weight, rather than its isolated factors, supplies finite support downstream. -/
theorem compiled_eq (v : K) (hv : v ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin r) K) (u : Fin r → K) (hu : ∀ i, u i ≠ 0)
    (g : QuadraticIndex r) (I T : Finset α) (hT : T ⊆ I) (t : α) (ht : t ∈ T)
    (a : α → AffineIndex r) (J : Finset β) (b : β → AffineIndex r)
    (lower offset : α → ℤ) (hl : ∀ i ∈ I, lower i ≤ offset i) (s n : Index r) :
    compiled v p u g I T t a J b lower offset s n =
      PolynomialPrefactor.source v p u g J b (n+s) *
        boundaryRest v I T t (fun i => (a i).eval n) lower offset := by
  have hshift := MixedSourceSubstitution.source_substitute v hv p u hu g
    (∅ : Finset α) a J b (translation s) n
  have hshift' : PolynomialPrefactor.source v p u g J b (n+s) =
      PolynomialPrefactor.source v
        (MixedSourceSubstitution.prefactor v p u (translation s))
        (MixedSourceSubstitution.adjustedBases v p u (translation s))
        (g.substitute (translation s)) J
        (fun i => (b i).substitute (translation s)) n := by
    simpa only [translation_eval, MixedFactorialRelation.source,
      NumeratorFactorialProduct.source, Finset.prod_empty, mul_one] using hshift
  rw [hshift', boundaryRest_eq_guarded_product v hq I T hT t ht _ lower offset hl]
  simp only [compiled, MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, PhaseReciprocalProduct.source, ReciprocalProduct.source,
    NumeratorFactorialProduct.source, Finset.prod_disjSum, numeratorArgs,
    reciprocalArgs, Sum.elim_inl, Sum.elim_inr, add_eval, constant_eval,
    guardAffine_eval, NumeratorProductBoundary.guard, Finset.prod_mul_distrib]
  ring

theorem compiled_bases_ne_zero (v : K) (hv : v ≠ 0)
    (p : MvPolynomial (Fin r) K) (u : Fin r → K) (hu : ∀ i, u i ≠ 0)
    (s : Index r) (j : Fin r) :
    MixedSourceSubstitution.adjustedBases v p u (translation s) j ≠ 0 :=
  MixedSourceSubstitution.adjustedBases_ne_zero v hv p u hu _ j

end
end JonesRec.Holonomic.BoundaryRestCompiler

#print axioms JonesRec.Holonomic.BoundaryRestCompiler.compiled_eq
