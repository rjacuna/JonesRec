import Mathlib

/-!
# Characteristic polynomials along invariant subspaces

The characteristic polynomial multiplies in a short exact sequence of
finite-dimensional vector spaces with compatible endomorphisms. In particular,
the subspace need not admit an invariant complement. This is the linear-algebra
step needed for primary thickenings in `MULTIPLICITY_PLAN.md`.
-/

namespace JonesRec.Character

open Module Polynomial

theorem charpoly_restrict_quotient {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) (f : V →ₗ[K] V) (hf : W ≤ W.comap f) :
    f.charpoly = (f.restrict hf).charpoly * (W.mapQ W f hf).charpoly := by
  classical
  let bW := Module.finBasis K W
  let bQ := Module.finBasis K (V ⧸ W)
  let b := Basis.sumQuot bW bQ
  let A := LinearMap.toMatrix bW bW (f.restrict hf)
  let B : Matrix (Fin (finrank K W)) (Fin (finrank K (V ⧸ W))) K :=
    fun i j => b.repr (f (b (Sum.inr j))) (Sum.inl i)
  let D := LinearMap.toMatrix bQ bQ (W.mapQ W f hf)
  have hm : LinearMap.toMatrix b b f = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
      cases v with
      | inl k =>
        simp only [b, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, A,
          LinearMap.toMatrix_apply]
        apply Basis.sumQuot_repr_inl_of_mem
      | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr j =>
      cases v with
      | inl k =>
        have hz : W.mkQ (f (bW k)) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact hf (Submodule.coe_mem (bW k))
        simp [LinearMap.toMatrix_apply, b, hz]
      | inr l =>
        simp only [LinearMap.toMatrix_apply, Basis.sumQuot_repr_inr,
          Matrix.fromBlocks_apply₂₂, b, D]
        rw [← Basis.sumQuot_inr bW bQ l, W.mapQ_apply]
        simp
  rw [← LinearMap.charpoly_toMatrix f b, hm, Matrix.charpoly_fromBlocks_zero₂₁]
  simp only [A, D, LinearMap.charpoly_toMatrix]

theorem charpoly_of_intertwining_equiv {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (e : U ≃ₗ[K] V) (f : U →ₗ[K] U) (g : V →ₗ[K] V)
    (h : ∀ x, e (f x) = g (e x)) : g.charpoly = f.charpoly := by
  have he : e.conj f = g := by
    ext x
    change e (f (e.symm x)) = g x
    rw [h, e.apply_symm_apply]
  rw [← he, e.charpoly_conj]

/-- Exactness and intertwining, rather than a characteristic-polynomial
identity, are the hypotheses. No invariant splitting is assumed. -/
theorem charpoly_short_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (i : U →ₗ[K] V) (q : V →ₗ[K] W)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    (a : U →ₗ[K] U) (b : V →ₗ[K] V) (c : W →ₗ[K] W)
    (hab : ∀ x, i (a x) = b (i x)) (hbc : ∀ x, q (b x) = c (q x)) :
    b.charpoly = a.charpoly * c.charpoly := by
  classical
  let N := LinearMap.ker q
  have hb : N ≤ N.comap b := by
    intro x hx
    change q (b x) = 0
    rw [hbc, show q x = 0 from hx, map_zero]
  let e : U ≃ₗ[K] N := LinearEquiv.ofBijective
    (i.codRestrict N (fun x => by
      change i x ∈ LinearMap.ker q
      rw [← hex]
      exact LinearMap.mem_range_self i x)) ⟨by
      intro x y h
      exact hi (congrArg Subtype.val h), by
      intro x
      have hx : x.val ∈ LinearMap.range i := by
        rw [hex]
        exact x.property
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Subtype.ext hy⟩⟩
  have ha : (b.restrict hb).charpoly = a.charpoly :=
    charpoly_of_intertwining_equiv e a (b.restrict hb) (fun x => Subtype.ext (hab x))
  let d := q.quotKerEquivOfSurjective hq
  have hc : c.charpoly = (N.mapQ N b hb).charpoly := by
    apply charpoly_of_intertwining_equiv d (N.mapQ N b hb) c
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => simpa [d, N] using hbc x
  rw [charpoly_restrict_quotient N b hb, ha, ← hc]

end JonesRec.Character

#print axioms JonesRec.Character.charpoly_restrict_quotient
#print axioms JonesRec.Character.charpoly_short_exact
