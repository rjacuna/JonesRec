import JonesRec.Holonomic.BoxRelationCompiler

namespace JonesRec.Holonomic.BoxRelationCompiler
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

/-- The computed coefficient-space relation before semantic substitution.
This also applies to envelopes with explicit inhomogeneous boundary terms. -/
theorem exists_polynomial_relation (A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) K)
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A * H + C) :
    ∃ c : Labels r A C → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (externalSize r A * internalSize r A C ^ r) * budget r A C) ∧
      ∑ i, c i • ExternalVariable.split (num (box r A C) (shift r A C i)) = 0 := by
  classical
  let p := fun i : Labels r A C => ExternalVariable.split (num (box r A C) (shift r A C i))
  have hd : ∀ i j, (num (box r A C) (shift r A C i)).degreeOf j ≤ budget r A C := by
    intro i j
    have h := hdegree _ _ (shift_mem_box A C i) (externalSize r A + internalSize r A C)
      (fun j => Fin.cases (by simp [box]) (fun _ => by simp [box]) j) j
    simpa [budget, Nat.mul_add] using h
  obtain ⟨c, hc, hb, hp⟩ := JonesRec.Ore.exists_bounded_rectangular_relation
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
    r A A C (budget r A C) p
    (by
      intro i e he j
      exact (le_degreeOf_of_mem_support j he).trans
        ((ExternalVariable.split_degree _ j).trans (hd i j.succ)))
    (fun i e => (ExternalVariable.split_coeff_degree _ e).trans (hd i 0))
  exact ⟨c, hc, hb, hp⟩

end JonesRec.Holonomic.BoxRelationCompiler
