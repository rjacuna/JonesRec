import JonesRec.Character.CharacteristicFiltration
import JonesRec.Character.FieldMultiplicity

/-!
# Multiplicity in a polynomial quotient

Multiplication by `ψ` on `K[X]/(f*g)` fits into the short exact sequence
`0 → K[X]/f → K[X]/(f*g) → K[X]/g → 0`, where the first map multiplies by
`g`. Coprimality is not required. Iteration therefore retains primary
multiplicities rather than discarding nilpotents.
-/

namespace JonesRec.Character

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

def quotientCharpoly (f : K[X]) (hf : f.Monic) (ψ : K[X]) : K[X] :=
  letI := hf.finite_adjoinRoot
  (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.mk f ψ)).charpoly

theorem quotientCharpoly_monic (f : K[X]) (hf : f.Monic) (ψ : K[X]) :
    (quotientCharpoly f hf ψ).Monic := by
  letI := hf.finite_adjoinRoot
  exact LinearMap.charpoly_monic _

theorem quotientCharpoly_natDegree (f : K[X]) (hf : f.Monic) (ψ : K[X]) :
    (quotientCharpoly f hf ψ).natDegree = f.natDegree := by
  letI := hf.finite_adjoinRoot
  rw [quotientCharpoly, LinearMap.charpoly_natDegree]
  exact (AdjoinRoot.powerBasis' hf).finrank

theorem quotientCharpoly_one (ψ : K[X]) : quotientCharpoly 1 monic_one ψ = 1 := by
  apply (quotientCharpoly_monic 1 monic_one ψ).natDegree_eq_zero.mp
  rw [quotientCharpoly_natDegree, natDegree_one]

def quotientMulInjection (f g : K[X]) (hf : f.Monic) :
    AdjoinRoot f →ₗ[K] AdjoinRoot (f*g) :=
  (AdjoinRoot.mkₐ (f*g)).toLinearMap ∘ₗ
    LinearMap.mulLeft K g ∘ₗ AdjoinRoot.modByMonicHom hf

theorem quotientMulInjection_mk (f g : K[X]) (hf : f.Monic) (a : K[X]) :
    quotientMulInjection f g hf (AdjoinRoot.mk f a) = AdjoinRoot.mk (f*g) (g*a) := by
  change AdjoinRoot.mk (f*g) (g*(a %ₘ f)) = _
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨-(a /ₘ f), ?_⟩
  rw [modByMonic_eq_sub_mul_div]
  ring

theorem quotientMulInjection_injective (f g : K[X]) (hf : f.Monic) (hg : g ≠ 0) :
    Function.Injective (quotientMulInjection f g hf) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  change quotientMulInjection f g hf x = 0 at hx
  induction x using AdjoinRoot.induction_on with
  | ih a =>
    rw [quotientMulInjection_mk, AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨b, hb⟩ := hx
    apply AdjoinRoot.mk_eq_zero.mpr
    refine ⟨b, ?_⟩
    apply mul_left_cancel₀ hg
    calc g*a = (f*g)*b := hb
         _ = g*(f*b) := by ring

def quotientMulProjection (f g : K[X]) : AdjoinRoot (f*g) →ₐ[K] AdjoinRoot g :=
  AdjoinRoot.algHomOfDvd K (f*g) g (dvd_mul_left g f)

theorem quotientMulProjection_mk (f g a : K[X]) :
    quotientMulProjection f g (AdjoinRoot.mk (f*g) a) = AdjoinRoot.mk g a := by
  change a.eval₂ (algebraMap K _) (AdjoinRoot.root g) = _
  exact AdjoinRoot.aeval_eq a

theorem quotientMulProjection_surjective (f g : K[X]) :
    Function.Surjective (quotientMulProjection f g) := by
  intro x
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk (f*g) a, quotientMulProjection_mk f g a⟩

theorem quotientMul_exact (f g : K[X]) (hf : f.Monic) :
    LinearMap.range (quotientMulInjection f g hf) =
      LinearMap.ker (quotientMulProjection f g).toLinearMap := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    induction a using AdjoinRoot.induction_on with
    | ih a =>
      change quotientMulProjection f g (quotientMulInjection f g hf (AdjoinRoot.mk f a)) = 0
      rw [quotientMulInjection_mk, quotientMulProjection_mk, AdjoinRoot.mk_eq_zero]
      exact dvd_mul_right g a
  · intro hx
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    change quotientMulProjection f g (AdjoinRoot.mk (f*g) a) = 0 at hx
    rw [quotientMulProjection_mk, AdjoinRoot.mk_eq_zero] at hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨AdjoinRoot.mk f b, quotientMulInjection_mk f g hf b⟩

theorem quotientCharpoly_mul (f g : K[X]) (hf : f.Monic) (hg : g.Monic) (ψ : K[X]) :
    quotientCharpoly (f*g) (hf.mul hg) ψ =
      quotientCharpoly f hf ψ * quotientCharpoly g hg ψ := by
  letI := hf.finite_adjoinRoot
  letI := hg.finite_adjoinRoot
  letI := (hf.mul hg).finite_adjoinRoot
  apply charpoly_short_exact (quotientMulInjection f g hf)
    (quotientMulProjection f g).toLinearMap
    (quotientMulInjection_injective f g hf hg.ne_zero)
    (quotientMulProjection_surjective f g) (quotientMul_exact f g hf)
  · intro x
    induction x using AdjoinRoot.induction_on with
    | ih a =>
      change quotientMulInjection f g hf (AdjoinRoot.mk f ψ * AdjoinRoot.mk f a) =
        AdjoinRoot.mk (f*g) ψ * quotientMulInjection f g hf (AdjoinRoot.mk f a)
      rw [← map_mul, quotientMulInjection_mk, quotientMulInjection_mk, ← map_mul]
      congr 1
      ring
  · intro x
    change quotientMulProjection f g (AdjoinRoot.mk (f*g) ψ * x) =
      AdjoinRoot.mk g ψ * quotientMulProjection f g x
    rw [map_mul, quotientMulProjection_mk]

theorem quotientCharpoly_pow (f : K[X]) (hf : f.Monic) (n : ℕ) (ψ : K[X]) :
    quotientCharpoly (f^n) (hf.pow n) ψ = (quotientCharpoly f hf ψ)^n := by
  induction n with
  | zero => simp [quotientCharpoly_one]
  | succ n ih =>
    simp only [pow_succ]
    rw [quotientCharpoly_mul _ _ (hf.pow n) hf, ih]

theorem quotientCharpoly_prod {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (hf : ∀ i, (f i).Monic) (ψ : K[X]) :
    quotientCharpoly (∏ i ∈ s, f i) (monic_prod_of_monic s f (fun i _ => hf i)) ψ =
      ∏ i ∈ s, quotientCharpoly (f i) (hf i) ψ := by
  classical
  induction s using Finset.induction with
  | empty => simp [quotientCharpoly_one]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [quotientCharpoly_mul _ _ (hf i)
      (monic_prod_of_monic s f (fun j _ => hf j)), ih]

open scoped IntermediateField in
theorem quotientCharpoly_irreducible (f : K[X]) (hf : f.Monic)
    [Fact (Irreducible f)] (ψ : K[X]) :
    quotientCharpoly f hf ψ =
      (minpoly K (AdjoinRoot.mk f ψ)) ^
        Module.finrank K⟮AdjoinRoot.mk f ψ⟯ (AdjoinRoot f) := by
  letI := hf.finite_adjoinRoot
  exact multiplication_charpoly (AdjoinRoot.mk f ψ)

open scoped IntermediateField in
/-- Both primary multiplicity and field-map degree occur in the exponent.
The family need not be pairwise distinct; repeated image factors simply
multiply again. -/
theorem quotientCharpoly_factorization {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (hf : ∀ i, (f i).Monic)
    [∀ i, Fact (Irreducible (f i))] (e : ι → ℕ) (ψ : K[X]) :
    quotientCharpoly (∏ i ∈ s, (f i)^(e i))
      (monic_prod_of_monic s _ (fun i _ => (hf i).pow (e i))) ψ =
      ∏ i ∈ s, (minpoly K (AdjoinRoot.mk (f i) ψ)) ^
        (e i * Module.finrank K⟮AdjoinRoot.mk (f i) ψ⟯ (AdjoinRoot (f i))) := by
  rw [quotientCharpoly_prod s _ (fun i => (hf i).pow (e i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [quotientCharpoly_pow _ (hf i), quotientCharpoly_irreducible _ (hf i),
    ← pow_mul, Nat.mul_comm]

end
end JonesRec.Character

#print axioms JonesRec.Character.quotientCharpoly_mul
#print axioms JonesRec.Character.quotientCharpoly_factorization
