import JonesRec.Holonomic.RectangularMultisum
import JonesRec.Holonomic.PhaseReciprocalRelation

/-! From actual polynomial envelopes to nonzero scalar multisum recurrences.
The construction includes finite-dimensional dependence and exact summation.
The quantitative coefficient bound controls Q-degree, not base-q span. -/
namespace JonesRec.Holonomic.BoxRelationCompiler
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

/-- The complete envelope-to-scalar-recurrence composition. There is no
annihilator or successful source-relation search among its hypotheses. -/
theorem exists_multisum_recurrence (v : K) (F : Seq (r+1) K) (A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) K)
    (env clear : (Fin (r+1) → ℕ) → Index (r+1) → K)
    (hclear : ∀ b n, clear b n ≠ 0)
    (hsource : ∀ b n s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) →
      eval (fun j => v ^ n j) (num b s) * env b n = clear b n * F (n+s))
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A * H + C)
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => F (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin (externalSize r A) → Polynomial K, (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤
        (externalSize r A * internalSize r A C ^ r) * budget r A C) ∧
      ∀ n : ℕ, ∑ j, (b j).eval (v ^ (n : ℤ)) *
        (∑ᶠ k : Index r, F (Fin.cons ((n+j.val : ℕ) : ℤ) k)) = 0 := by
  obtain ⟨c, hc, hd, hrel⟩ := exists_kFree_relation v F A C num env clear hclear hsource hdegree
  exact exists_multisum_recurrence_of_rectangular_relation v F _ c hc hd hrel hfinite

end JonesRec.Holonomic.BoxRelationCompiler

namespace JonesRec.Holonomic.PhaseReciprocalProduct
variable {K α : Type*} [Field K] {r : ℕ}

/-- Genuine scalar recurrence for a quadratic phase times reciprocal factorials,
with every compiler obligation discharged from the explicit presentation.
Only scalar genericity and actual slice finite support remain as hypotheses. -/
theorem exists_multisum_recurrence
    (v : K) (hv : v ≠ 0) (hd : v-v⁻¹ ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (g : QuadraticIndex (r+1)) (I : Finset α) (a : α → AffineIndex (r+1))
    (hfinite : ∀ n : ℕ, Function.HasFiniteSupport
      (fun k : Index r => source v g I a (Fin.cons (n : ℤ) k))) :
    ∃ b : Fin (BoxRelationCompiler.externalSize r (complexity g I a)) → Polynomial K,
      (∃ j, b j ≠ 0) ∧
      (∀ j, (b j).natDegree ≤
        (BoxRelationCompiler.externalSize r (complexity g I a) *
          BoxRelationCompiler.internalSize r (complexity g I a) 0 ^ r) *
            BoxRelationCompiler.budget r (complexity g I a) 0) ∧
      ∀ n : ℕ, ∑ j, (b j).eval (v ^ (n : ℤ)) *
        (∑ᶠ k : Index r, source v g I a (Fin.cons ((n+j.val : ℕ) : ℤ) k)) = 0 := by
  obtain ⟨c, hc, hb, hlocal⟩ := exists_kFree_relation v hv hd hq g I a
  exact exists_multisum_recurrence_of_rectangular_relation v (source v g I a)
    _ c hc hb hlocal hfinite

end JonesRec.Holonomic.PhaseReciprocalProduct
