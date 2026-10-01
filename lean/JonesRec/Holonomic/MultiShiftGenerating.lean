import JonesRec.Holonomic.ShiftGenerating
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Finite lattice sources can be encoded by one generating variable. Only
finitely many shift tuples must remain distinct; source collisions are summed.
-/
namespace JonesRec.Holonomic
open Polynomial
open scoped LaurentPolynomial
noncomputable section

/-- A finite set of distinct integer tuples admits a separating additive
integer functional. Polynomial evaluation supplies Kronecker weights. -/
theorem exists_separating_lattice_map {κ : Type*} [Fintype κ] (r : ℕ)
    (shift : κ → Fin r → ℤ) (hinj : Function.Injective shift) :
    ∃ ψ : (Fin r → ℤ) →+ ℤ, Function.Injective (fun l => ψ (shift l)) := by
  classical
  let pairs := (Finset.univ : Finset (κ × κ)).filter (fun ab => ab.1 ≠ ab.2)
  let p : ℤ[X] := ∏ ab ∈ pairs, (ofFn r (shift ab.1) - ofFn r (shift ab.2))
  have hp : p ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ab hab h
    have he := sub_eq_zero.mp h
    have hs : shift ab.1 = shift ab.2 := by
      funext j
      have := congrArg (fun q : ℤ[X] => q.coeff j) he
      simpa using this
    exact (Finset.mem_filter.mp hab).2 (hinj hs)
  obtain ⟨t, ht⟩ : ∃ t : ℤ, p.eval t ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.zero_of_eval_zero p h)
  let ψ : (Fin r → ℤ) →+ ℤ :=
    (Polynomial.evalRingHom t).toAddMonoidHom.comp (ofFn r).toAddMonoidHom
  refine ⟨ψ, ?_⟩
  intro a b hab
  by_contra hn
  have hmem : (a,b) ∈ pairs := by simp [pairs, hn]
  have hz : (ofFn r (shift a) - ofFn r (shift b)).eval t = 0 := by
    rw [Polynomial.eval_sub]
    exact sub_eq_zero.mpr hab
  apply ht
  change (∏ ab ∈ pairs, (ofFn r (shift ab.1) - ofFn r (shift ab.2))).eval t = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hmem hz

/-- Pushforward of a finite lattice source. Distinct source indices may collide;
their coefficients are added, so the total sum is preserved. -/
def latticePushforward {K G : Type*} [CommRing K] [AddCommGroup G]
    (ψ : G →+ ℤ) (source : AddMonoidAlgebra K G) : K[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom K ψ source

theorem latticePushforward_sum {K G : Type*} [CommRing K] [AddCommGroup G]
    (ψ : G →+ ℤ) (source : AddMonoidAlgebra K G) :
    (latticePushforward ψ source).coeff.sum (fun _ a => a) =
      source.coeff.sum (fun _ a => a) := by
  change (Finsupp.mapDomain ψ source.coeff).sum (fun _ a => a) = _
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- Summing over fibers of an additive lattice map transports the complete
pointwise relation, including every boundary index. -/
theorem latticePushforward_relation
    {R K G ι κ : Type*} [CommRing R] [CommRing K] [AddCommGroup G]
    [Fintype ι] [Fintype κ]
    (φ : R →+* K) (ψ : G →+ ℤ) (shift : κ → G) (c : ι → κ → R)
    (source : ι → AddMonoidAlgebra K G)
    (hlocal : ∀ k, ∑ i, ∑ l, φ (c i l) * (source i).coeff (k + shift l) = 0) :
    ∀ k : ℤ, ∑ i, ∑ l, φ (c i l) *
      (latticePushforward ψ (source i)).coeff (k + ψ (shift l)) = 0 := by
  classical
  have hgroup : (∑ i, ∑ l, AddMonoidAlgebra.single (-shift l) (φ (c i l)) *
      source i) = 0 := by
    apply AddMonoidAlgebra.coeff_injective
    ext k
    simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_neg, add_comm,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hlocal k
  have hmap := congrArg (AddMonoidAlgebra.mapDomainRingHom K ψ) hgroup
  simp only [map_sum, map_mul, map_zero] at hmap
  intro k
  have hcoeff := congrArg (fun f : K[T;T⁻¹] => f.coeff k) hmap
  simpa only [AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, map_neg,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_neg, add_comm,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, latticePushforward,
    AddMonoidAlgebra.mapDomainRingHom_apply] using hcoeff

/-- An arbitrary finite-dimensional integer lattice source gives a nonzero
ordinary generating relation. The separating map and common shifts are chosen
inside the proof. Every coefficient remains in the supplied additive band. -/
theorem exists_generating_relation_of_lattice_source
    {R K α ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (r : ℕ) (φ : α → R →+* K)
    (shift : κ → Fin r → ℤ) (hinj : Function.Injective shift)
    (c : ι → κ → R) (B : AddSubgroup R) (hB : ∀ i l, c i l ∈ B)
    (T : α → ι → (Fin r → ℤ) → K)
    (hT : ∀ n i, Function.HasFiniteSupport (T n i))
    (hc : ∃ i l, c i l ≠ 0)
    (hlocal : ∀ n k, ∑ i, ∑ l, φ n (c i l) * T n i (k + shift l) = 0) :
    ∃ p : ι → R[X], ∃ F : α → ι → K[X],
      (∃ i, p i ≠ 0) ∧ (∀ i k, (p i).coeff k ∈ B) ∧
      (∀ n i, (F n i).eval 1 = ∑ᶠ k, T n i k) ∧
      ∀ n, ∑ i, (p i).map (φ n) * F n i = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_separating_lattice_map r shift hinj
  let L : ℤ := ∑ l, |ψ (shift l)|
  have hL : ∀ l, ψ (shift l) ≤ L := by
    intro l
    apply le_trans (le_abs_self _)
    exact Finset.single_le_sum (fun j _ => abs_nonneg (ψ (shift j))) (Finset.mem_univ l)
  let source : α → ι → AddMonoidAlgebra K (Fin r → ℤ) := fun n i =>
    AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (T n i) (hT n i))
  obtain ⟨F, hp, hF, hrel⟩ := exists_uniform_polynomial_relation_of_shifted_relation
    φ (fun l => ψ (shift l)) hψ L hL c
    (fun n i => latticePushforward ψ (source n i)) hc
    (fun n => latticePushforward_relation (φ n) ψ shift c (source n) (hlocal n))
  refine ⟨fun i => shiftCoefficient (fun l => ψ (shift l)) L (c i), F, hp,
    fun i k => shiftCoefficient_coeff_mem B _ _ _ (hB i) k, ?_, hrel⟩
  intro n i
  rw [hF n i, latticePushforward_sum]
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro k hk
  exact Finsupp.mem_support_iff.mpr hk

/-- Nonzero Taylor extraction after exact lattice pushforward. This is the
summed-source relation, obtained without assuming a telescope or a recurrence
for the sum. Coefficient bands survive both operations. -/
theorem exists_summed_relation_of_lattice_source
    {R K α ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] [Fintype κ]
    (r : ℕ) (φ : α → R →+* K)
    (shift : κ → Fin r → ℤ) (hinj : Function.Injective shift)
    (c : ι → κ → R) (B : AddSubgroup R) (hB : ∀ i l, c i l ∈ B)
    (T : α → ι → (Fin r → ℤ) → K)
    (hT : ∀ n i, Function.HasFiniteSupport (T n i))
    (hc : ∃ i l, c i l ≠ 0)
    (hlocal : ∀ n k, ∑ i, ∑ l, φ n (c i l) * T n i (k + shift l) = 0) :
    ∃ a : ι → R, (∃ i, a i ≠ 0) ∧ (∀ i, a i ∈ B) ∧
      ∀ n, ∑ i, φ n (a i) * (∑ᶠ k, T n i k) = 0 := by
  classical
  obtain ⟨p, F, hp, hband, hF, hrel⟩ := exists_generating_relation_of_lattice_source
    r φ shift hinj c B hB T hT hc hlocal
  obtain ⟨a, ha, hB, hsum⟩ := exists_uniform_eval_one_relation_mem
    Finset.univ p φ F B (by simpa using hband) (by simpa using hp) (by simpa using hrel)
  refine ⟨a, by simpa using ha, by simpa using hB, ?_⟩
  intro n
  simpa [hF] using hsum n

end
end JonesRec.Holonomic
