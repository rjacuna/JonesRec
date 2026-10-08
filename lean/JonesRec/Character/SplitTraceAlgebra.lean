import JonesRec.Character.TorusFamilyMultiplicity

/-! A split separable finite polynomial algebra is exactly the product of
one copy of the base field per root. This identifies the summands behind
the torus longitude's repeated norm factor. -/
namespace JonesRec.Character
open Polynomial

noncomputable def rootEvaluation {K : Type*} [Field K] (f : K[X]) :
    AdjoinRoot f →ₐ[K] ((f.rootSet K) → K) :=
  AlgHom.pi (fun r => AdjoinRoot.liftAlgHom f (Algebra.ofId K K) r.val
    (by simpa using Polynomial.aeval_eq_zero_of_mem_rootSet r.property))

@[simp] theorem rootEvaluation_mk {K : Type*} [Field K] (f g : K[X]) (r : f.rootSet K) :
    rootEvaluation f (AdjoinRoot.mk f g) r = g.eval r.val := by
  simp [rootEvaluation,AdjoinRoot.liftAlgHom_mk]

theorem rootEvaluation_injective {K : Type*} [Field K]
    (f : K[X]) (hf : f.Monic) (hs : f.Separable) (hsp : f.Splits) : Function.Injective (rootEvaluation f) := by
  apply (injective_iff_map_eq_zero (rootEvaluation f)).2
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    apply AdjoinRoot.mk_eq_zero.mpr
    by_cases hg : g=0
    · simp [hg]
    apply hsp.dvd_of_roots_le_roots hf.ne_zero
    rw [Multiset.le_iff_subset (Polynomial.nodup_roots hs)]
    intro a ha
    apply (Polynomial.mem_roots hg).2
    have hr : a ∈ f.rootSet K := by
      apply (Polynomial.mem_rootSet_of_ne hf.ne_zero).2
      simpa using (Polynomial.mem_roots hf.ne_zero).1 ha
    have he := congrFun hx ⟨a,hr⟩
    simpa only [rootEvaluation_mk,Pi.zero_apply,Polynomial.IsRoot] using he

noncomputable def splitRootEquiv {K : Type*} [Field K]
    (f : K[X]) (hf : f.Monic) (hs : f.Separable) (hsp : f.Splits) :
    AdjoinRoot f ≃ₐ[K] ((f.rootSet K) → K) := by
  letI := hf.finite_adjoinRoot
  have hd : Module.finrank K (AdjoinRoot f)=Module.finrank K ((f.rootSet K) → K) := by
    calc
      _ = f.natDegree := (AdjoinRoot.powerBasis' hf).finrank
      _ = Fintype.card (f.rootSet K) := (Polynomial.card_rootSet_eq_natDegree (K:=K) hs (by simpa using hsp)).symm
      _ = _ := by simp
  exact AlgEquiv.ofBijective (rootEvaluation f) ⟨rootEvaluation_injective f hf hs hsp,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=(rootEvaluation f).toLinearMap) hd).1 (rootEvaluation_injective f hf hs hsp)⟩

namespace TorusTrace

noncomputable def family_split (K : Type*) [Field K] [Algebra ℂ K] (n : ℕ) :
    FamilyAlgebra K n ≃ₐ[K] (((equation K n).rootSet K) → K) :=
  splitRootEquiv _ (equation_monic_degree n).1
    (by simpa only [equation_map] using (equation_separable (K:=ℂ) n).map (f:=algebraMap ℂ K))
    (by simpa only [equation_map] using (IsAlgClosed.splits (equation ℂ n)).map (algebraMap ℂ K))

theorem family_split_longitude {K : Type*} [Field K] [Algebra ℂ K]
    (n : ℕ) (s : Kˣ) (r : (equation K n).rootSet K) :
    family_split K n (familyLongitude s n) r = -(↑s⁻¹:K)^(4*n+2) := by
  rw [familyLongitude_eq,AlgEquiv.commutes]
  rfl

end TorusTrace
end JonesRec.Character
#print axioms JonesRec.Character.splitRootEquiv
#print axioms JonesRec.Character.TorusTrace.family_split_longitude
