import JonesRec.TL.TetEngine

/-! Integer-lattice support for the actual tetrahedron summand used by the
plat engine. This supplies the boundary semantics needed by finite summation. -/
namespace JonesRec.Holonomic.PlatTerms
open JonesRec.QSeries JonesRec.TLC
variable {K : Type*} [Field K]

theorem tetK_finite_support (v : K) (a1 a2 a3 a4 b1 b2 b3 : ℤ) :
    Function.HasFiniteSupport (tetK v a1 a2 a3 a4 b1 b2 b3) := by
  apply (Set.finite_Icc a1 b1).subset
  intro k hk
  change tetK v a1 a2 a3 a4 b1 b2 b3 k ≠ 0 at hk
  constructor
  · by_contra h
    exact hk (tetK_eq_zero v (Or.inl (by omega)))
  · by_contra h
    exact hk (tetK_eq_zero v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))

/-- On the nonnegative label domain of the engine, its bounded sum is exactly
the full integer-lattice sum. Values outside the range vanish by factorial
support; there is no assumed boundary equality. -/
theorem tetZ_eq_finsum (v : K) (a1 a2 a3 a4 b1 b2 b3 : ℤ)
    (ha : 0 ≤ a1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) :
    tetZ v a1 a2 a3 a4 b1 b2 b3 =
      tetP v a1 a2 a3 a4 b1 b2 b3 *
        ∑ᶠ k : ℤ, tetK v a1 a2 a3 a4 b1 b2 b3 k := by
  classical
  let s := (Finset.range ((b1 + b2 + b3).toNat + 1)).image (fun k : ℕ => (k : ℤ))
  have hs : Function.support (tetK v a1 a2 a3 a4 b1 b2 b3) ⊆ s := by
    intro k hk
    change tetK v a1 a2 a3 a4 b1 b2 b3 k ≠ 0 at hk
    have hlow : a1 ≤ k := by
      by_contra h
      exact hk (tetK_eq_zero v (Or.inl (by omega)))
    have hhigh : k ≤ b1 := by
      by_contra h
      exact hk (tetK_eq_zero v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    apply Finset.mem_image.mpr
    refine ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  unfold tetZ
  congr 1
  exact (Finset.sum_image (fun i _ j _ hij => Int.ofNat_inj.mp hij)).symm

end JonesRec.Holonomic.PlatTerms

#print axioms JonesRec.Holonomic.PlatTerms.tetZ_eq_finsum
