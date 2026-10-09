import JonesRec.Character.QuotientMultiplicity
import Mathlib.Algebra.Algebra.Prod

/-! Polynomial CRT as an algebra equivalence, with the multiplication action.
Distinct factors are not enough: the hypotheses are actual coprimality over
the coefficient field. No splitting over an unlocalized two-variable ring
is asserted. -/
namespace JonesRec.Character
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def polynomialCRTMap (f g : K[X]) :
    AdjoinRoot (f*g) →ₐ[K] (AdjoinRoot f × AdjoinRoot g) :=
  (AdjoinRoot.algHomOfDvd K (f*g) f (dvd_mul_right f g)).prod
    (AdjoinRoot.algHomOfDvd K (f*g) g (dvd_mul_left g f))

@[simp] theorem polynomialCRTMap_mk (f g a : K[X]) :
    polynomialCRTMap f g (AdjoinRoot.mk (f*g) a) =
      (AdjoinRoot.mk f a, AdjoinRoot.mk g a) := by
  apply Prod.ext
  all_goals
    change a.eval₂ (algebraMap K _) (AdjoinRoot.root _) = _
    exact AdjoinRoot.aeval_eq a

theorem polynomialCRTMap_injective (f g : K[X]) (h : IsCoprime f g) :
    Function.Injective (polynomialCRTMap f g) := by
  apply (injective_iff_map_eq_zero (polynomialCRTMap f g)).2
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih a =>
    rw [polynomialCRTMap_mk] at hx
    apply AdjoinRoot.mk_eq_zero.mpr
    exact h.mul_dvd (AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hx))
      (AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hx))

def polynomialCRT (f g : K[X]) (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime f g) : AdjoinRoot (f*g) ≃ₐ[K] (AdjoinRoot f × AdjoinRoot g) := by
  letI := hf.finite_adjoinRoot
  letI := hg.finite_adjoinRoot
  letI := (hf.mul hg).finite_adjoinRoot
  have hd : Module.finrank K (AdjoinRoot (f*g)) =
      Module.finrank K (AdjoinRoot f × AdjoinRoot g) := by
    rw [Module.finrank_prod, (AdjoinRoot.powerBasis' hf).finrank,
      (AdjoinRoot.powerBasis' hg).finrank,
      (AdjoinRoot.powerBasis' (hf.mul hg)).finrank]
    change (f*g).natDegree = f.natDegree + g.natDegree
    exact hf.natDegree_mul hg
  have hi := polynomialCRTMap_injective f g h
  exact AlgEquiv.ofBijective (polynomialCRTMap f g) ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (polynomialCRTMap f g).toLinearMap) hd).1 hi⟩

@[simp] theorem polynomialCRT_mk (f g : K[X]) (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime f g) (a : K[X]) :
    polynomialCRT f g hf hg h (AdjoinRoot.mk (f*g) a) =
      (AdjoinRoot.mk f a, AdjoinRoot.mk g a) := polynomialCRTMap_mk f g a

theorem polynomialCRT_multiplication (f g : K[X]) (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime f g) (a : K[X]) (v : AdjoinRoot (f*g)) :
    polynomialCRT f g hf hg h (AdjoinRoot.mk (f*g) a * v) =
      (AdjoinRoot.mk f a, AdjoinRoot.mk g a) * polynomialCRT f g hf hg h v := by
  rw [map_mul, polynomialCRT_mk]

def polynomialCRTThree (f g h : K[X]) (hf : f.Monic) (hg : g.Monic) (hh : h.Monic)
    (hfg : IsCoprime f g) (hfh : IsCoprime f h) (hgh : IsCoprime g h) :
    AdjoinRoot (f*(g*h)) ≃ₐ[K] (AdjoinRoot f × (AdjoinRoot g × AdjoinRoot h)) :=
  (polynomialCRT f (g*h) hf (hg.mul hh) (hfg.mul_right hfh)).trans
    (AlgEquiv.prodCongr (AlgEquiv.refl) (polynomialCRT g h hg hh hgh))

theorem isCoprime_of_scaled_bezout (f g a b : K[X]) (d : K) (hd : d ≠ 0)
    (he : a*f+b*g=C d) : IsCoprime f g := by
  refine ⟨C d⁻¹*a, C d⁻¹*b, ?_⟩
  calc
    C d⁻¹*a*f+C d⁻¹*b*g = C d⁻¹*(a*f+b*g) := by ring
    _ = 1 := by rw [he, ← C_mul, inv_mul_cancel₀ hd, C_1]

end
end JonesRec.Character
#print axioms JonesRec.Character.polynomialCRT
#print axioms JonesRec.Character.polynomialCRT_multiplication
#print axioms JonesRec.Character.polynomialCRTThree
