import JonesRec.Holonomic.PolynomialPrefactor
import JonesRec.Holonomic.RectangularMultisum

namespace JonesRec.Holonomic.PolynomialPrefactor
variable {K α : Type*} [Field K] {r : ℕ}

/-- Genuine scalar recurrence for polynomial, geometric and quadratic factors
 times a product of reciprocal factorials,
with every compiler obligation discharged from the explicit presentation.
Only scalar genericity and actual slice finite support remain as hypotheses. -/
theorem exists_multisum_recurrence
    (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (p : MvPolynomial (Fin (r+1)) K) (u : Fin (r+1) → K) (hu : ∀ j, u j ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v p u g I a (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin (BoxRelationCompiler.externalSize r (PhaseReciprocalProduct.complexity g I a)) → Polynomial K,
      (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤
        (BoxRelationCompiler.externalSize r (PhaseReciprocalProduct.complexity g I a) *
          BoxRelationCompiler.internalSize r (PhaseReciprocalProduct.complexity g I a) (prefactorDegree p) ^ r) *
            BoxRelationCompiler.budget r (PhaseReciprocalProduct.complexity g I a) (prefactorDegree p)) ∧
      ∀ n : ℕ, ∑ j, (b j).eval (v ^ (n : ℤ)) *
        (∑ᶠ k : Index r, source v p u g I a (Fin.cons ((n+j.val : ℕ) : ℤ) k)) = 0 := by
  obtain ⟨c, hc, hb, hlocal⟩ := exists_kFree_relation v hv hd hq p u hu g I a
  exact exists_multisum_recurrence_of_rectangular_relation v (source v p u g I a)
    _ c hc hb hlocal hfinite

end JonesRec.Holonomic.PolynomialPrefactor

#print axioms JonesRec.Holonomic.PolynomialPrefactor.exists_multisum_recurrence
