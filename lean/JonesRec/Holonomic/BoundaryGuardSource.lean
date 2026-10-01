import JonesRec.Holonomic.AffineGuardRecipe
import JonesRec.Holonomic.MixedSourceSubstitution

namespace JonesRec.Holonomic.NumeratorProductBoundary
open QSeries
variable {K α : Type*} [Field K] [DecidableEq α]

noncomputable def guard (v : K) (m : ℤ) := factorialZ v m * rf v m

theorem interior_eq_guard (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (m lower offset : ℤ) (hl : lower ≤ offset) :
    interior v m lower offset = factorialZ v (m+offset) * guard v (m+lower) := by
  rw [guard, FactorialRecipe.factorialZ_mul_rf v hq]
  by_cases hm : 0 ≤ m+lower
  · rw [if_pos hm, mul_one]
    exact (factorialZ_common_envelope v m lower offset hl hm).symm
  · simp [interior, factorialZ_of_neg v (by omega : m+lower < 0), hm]

theorem defect_eq_guard (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (m lower offset : ℤ) (hl : lower ≤ offset) :
    numeratorDefect v m lower offset = factorialZ v (m+offset) * guard v (-m-lower-1) := by
  change factorialZ v (m+offset) - interior v m lower offset = _
  rw [interior_eq_guard v hq m lower offset hl]
  simp only [guard, FactorialRecipe.factorialZ_mul_rf v hq]
  by_cases hm : 0 ≤ m+lower
  · rw [if_pos hm, if_neg (by omega)]
    ring
  · rw [if_neg hm, if_pos (by omega)]
    ring

noncomputable def guardArgument (T : Finset α) (m lower : α → ℤ) (t : α) :=
  if t ∈ T then -m t-lower t-1 else m t+lower t

/-- Every boundary piece is one full shifted product with additional affine
guards, rather than a signed combination of unrelated source expressions. -/
theorem boundaryTerm_eq_guarded_product (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (I T : Finset α) (hT : T ⊆ I) (m lower offset : α → ℤ)
    (hl : ∀ t ∈ I, lower t ≤ offset t) :
    boundaryTerm v I T m lower offset =
      (∏ t ∈ I, factorialZ v (m t+offset t)) *
        ∏ t ∈ I, guard v (guardArgument T m lower t) := by
  classical
  have hdis : Disjoint T (I \ T) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hun : T ∪ (I \ T) = I := Finset.union_sdiff_of_subset hT
  conv_rhs => rw [← Finset.prod_mul_distrib, ← hun, Finset.prod_union hdis]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro t ht
    rw [defect_eq_guard v hq _ _ _ (hl t (hT ht))]
    simp [guardArgument, ht]
  · apply Finset.prod_congr rfl
    intro t ht
    rw [interior_eq_guard v hq _ _ _ (hl t (Finset.mem_sdiff.mp ht).1)]
    simp [guardArgument, (Finset.mem_sdiff.mp ht).2]

theorem boundaryRest_eq_guarded_product (v : K)
    (hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0)
    (I T : Finset α) (hT : T ⊆ I) (t : α) (ht : t ∈ T)
    (m lower offset : α → ℤ) (hl : ∀ u ∈ I, lower u ≤ offset u) :
    boundaryRest v I T t m lower offset =
      (∏ u ∈ I.erase t, factorialZ v (m u+offset u)) *
        ∏ u ∈ I.erase t, guard v (guardArgument T m lower u) := by
  have hsets : (I.erase t) \ (T.erase t) = I \ T := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne,hu⟩,hnot⟩
      exact ⟨hu, fun h => hnot ⟨hne,h⟩⟩
    · rintro ⟨hu,hnot⟩
      exact ⟨⟨fun he => hnot (he.symm ▸ ht),hu⟩,fun h => hnot h.2⟩
  have he : boundaryRest v I T t m lower offset =
      boundaryTerm v (I.erase t) (T.erase t) m lower offset := by
    simp only [boundaryRest, boundaryTerm, hsets]
  rw [he, boundaryTerm_eq_guarded_product v hq _ _ (Finset.erase_subset_erase t hT)
    _ _ _ (fun u hu => hl u (Finset.mem_of_mem_erase hu))]
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  have hne := Finset.ne_of_mem_erase hu
  simp only [guardArgument, Finset.mem_erase]
  by_cases h : u ∈ T
  · rw [if_pos h, if_pos ⟨hne,h⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.2)]

end JonesRec.Holonomic.NumeratorProductBoundary
#print axioms JonesRec.Holonomic.NumeratorProductBoundary.boundaryTerm_eq_guarded_product
