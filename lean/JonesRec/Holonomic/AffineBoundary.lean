import JonesRec.Holonomic.ProperNumeratorEnvelope

/-! Exact elimination of numerator-factorial boundary strips with arbitrary
nonzero integer slope. Divisibility guards are retained explicitly. -/
namespace JonesRec.Holonomic
variable {K : Type*} [Field K]

theorem affine_level_iff (s c t k : ℤ) (hs : s ≠ 0) :
    s * k + c = t ↔ s ∣ t-c ∧ k = (t-c)/s := by
  constructor
  · intro h
    have he : t-c = s*k := by omega
    rw [he]
    exact ⟨dvd_mul_right _ _, by simp [hs]⟩
  · rintro ⟨hd, rfl⟩
    have he := Int.mul_ediv_cancel' hd
    omega

theorem affine_level_finiteSupport (a : ℤ → K) (s c t : ℤ) (hs : s ≠ 0) :
    Function.HasFiniteSupport (fun k => if s*k+c=t then a k else 0) := by
  apply (Set.finite_singleton ((t-c)/s)).subset
  intro k hk
  have he : s*k+c=t := by
    by_contra hn
    exact hk (by simp [hn])
  exact (affine_level_iff s c t k hs).mp he |>.2

theorem finsum_affine_level (a : ℤ → K) (s c t : ℤ) (hs : s ≠ 0) :
    (∑ᶠ k : ℤ, if s*k+c=t then a k else 0) =
      if s ∣ t-c then a ((t-c)/s) else 0 := by
  classical
  by_cases hd : s ∣ t-c
  · rw [if_pos hd]
    have he : ∀ k, (s*k+c=t) ↔ k=(t-c)/s := by
      intro k
      rw [affine_level_iff s c t k hs]
      simp [hd]
    simp_rw [he]
    rw [finsum_eq_single _ ((t-c)/s) (by intro k hk; simp [hk])]
    simp
  · have he : ∀ k, ¬s*k+c=t := by
      intro k hk
      exact hd ((affine_level_iff s c t k hs).mp hk).1
    simp [he, hd]

/-- Boundary elimination evaluates the remaining weight at finitely many
integer points. Nonintegral intersections contribute zero, rather than a
rounded evaluation. No support assumption on the weight is required. -/
theorem finsum_numeratorDefect_affine (v : K) (a : ℤ → K)
    (s c lower offset : ℤ) (hs : s ≠ 0) (hl : lower ≤ offset) :
    (∑ᶠ k : ℤ, a k * numeratorDefect v (s*k+c) lower offset) =
      ∑ j ∈ Finset.range (offset-lower).toNat,
        if s ∣ -offset+(j:ℤ)-c then
          a ((-offset+(j:ℤ)-c)/s) * JonesRec.QSeries.qfac v j else 0 := by
  classical
  simp_rw [numeratorDefect_eq_sum v _ lower offset hl, Finset.mul_sum,
    mul_ite, mul_zero]
  rw [finsum_sum_comm]
  · apply Finset.sum_congr rfl
    intro j _
    exact finsum_affine_level (fun k => a k * JonesRec.QSeries.qfac v j)
      s c (-offset+(j:ℤ)) hs
  · intro j _
    exact affine_level_finiteSupport (fun k => a k * JonesRec.QSeries.qfac v j)
      s c (-offset+(j:ℤ)) hs

/-- A numerator boundary removes one lattice coordinate. The other coordinates
are arbitrary, and the affine offset may depend on all of them. -/
theorem finsum_numeratorDefect_lattice {α : Type*} (v : K) (a : α × ℤ → K)
    (ha : Function.HasFiniteSupport a) (s : ℤ) (c : α → ℤ)
    (lower offset : ℤ) (hs : s ≠ 0) (hl : lower ≤ offset) :
    (∑ᶠ p : α × ℤ, a p * numeratorDefect v (s*p.2+c p.1) lower offset) =
      ∑ j ∈ Finset.range (offset-lower).toNat, ∑ᶠ x : α,
        if s ∣ -offset+(j:ℤ)-c x then
          a (x, (-offset+(j:ℤ)-c x)/s) * JonesRec.QSeries.qfac v j else 0 := by
  classical
  have hf : Function.HasFiniteSupport (fun p : α × ℤ =>
      a p * numeratorDefect v (s*p.2+c p.1) lower offset) := ha.mul_left _
  rw [finsum_curry _ hf]
  simp_rw [finsum_numeratorDefect_affine v _ s _ lower offset hs hl]
  apply finsum_sum_comm
  intro j _
  have hcomp : Function.HasFiniteSupport
      (fun x => a (x, (-offset+(j:ℤ)-c x)/s)) :=
    ha.fun_comp_of_injective (fun x y h => congrArg Prod.fst h)
  apply hcomp.subset
  intro x hx
  by_contra hz
  have hz' : a (x, (-offset+(j:ℤ)-c x)/s) = 0 := by
    simpa only [Function.mem_support, not_not] using hz
  exact hx (by simp only [hz', zero_mul, ite_self])

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.finsum_numeratorDefect_affine
#print axioms JonesRec.Holonomic.finsum_numeratorDefect_lattice
