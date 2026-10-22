import JonesRec.SkeinUV.SkeinReconstruction
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! Exact character reconstruction over a coefficient field independent of
its character variable. In particular this is not evaluation of K[X] at a
single element already in K, which is never injective.
-/
namespace JonesRec.SkeinUV.CharacterReconstruction
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The production encircling character with an independent variable z. -/
def character (A : Kˣ) : RatFunc K :=
  -(RatFunc.C ((A:K)^2) * RatFunc.X^4 +
    (RatFunc.C ((A:K)^2) * RatFunc.X^4)⁻¹)

/-- A nonconstant Laurent character remains transcendental over the
coefficient field. The proof uses its degree-eight polynomial relation. -/
theorem character_transcendental (A : Kˣ) : Transcendental K (character A) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c,hc⟩
  let z : RatFunc K := RatFunc.C ((A:K)^2) * RatFunc.X^4
  have hz : z≠0 := by
    dsimp [z]
    exact mul_ne_zero (by simp)
      (pow_ne_zero 4 RatFunc.X_ne_zero)
  have he : z^2+RatFunc.C c*z+1=0 := by
    change -(z+z⁻¹)=RatFunc.C c at hc
    have hh := congrArg (fun t : RatFunc K => t*z) hc
    rw [neg_mul,add_mul,inv_mul_cancel₀ hz] at hh
    linear_combination -hh
  have hp : (algebraMap K[X] (RatFunc K))
      (C ((A:K)^4)*X^8+C (c*(A:K)^2)*X^4+1)=0 := by
    convert he using 1
    simp [z,map_add,map_mul,map_pow,RatFunc.algebraMap_X,mul_pow]
    ring
  have hzero : (C ((A:K)^4)*X^8+C (c*(A:K)^2)*X^4+1 : K[X])=0 :=
    RatFunc.algebraMap_injective K (hp.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : K[X] => p.coeff 8) hzero
  simp only [coeff_add,coeff_C_mul_X_pow] at hcoeff
  norm_num [Polynomial.coeff_one] at hcoeff

/-- Scalar character equality really does determine a reconstructed
polynomial, provided z was not included in its coefficient field. -/
def observe (A : Kˣ) : K[X] →ₗ[K] RatFunc K :=
  (aeval (character A)).toLinearMap

theorem observe_injective (A : Kˣ) : Function.Injective (observe A) :=
  (transcendental_iff_injective.mp (character_transcendental A))

/-- A valid coordinate-basis identification and proved character injectivity
give a faithful observation. For production this is the meridian-identified
intermediate module, not the full two-punctured handlebody skein module. -/
def reconstruction (S : SkeinReconstruction.Presentation K)
    (basis : K[X] ≃ₗ[K] S.Module) (A : Kˣ) :
    SkeinReconstruction.Reconstruction S (RatFunc K) where
  realize := basis.toLinearMap
  observe := (observe A).comp basis.symm.toLinearMap
  faithful := (observe_injective A).comp basis.symm.injective

@[simp] theorem reconstruction_scalar (S : SkeinReconstruction.Presentation K)
    (basis : K[X] ≃ₗ[K] S.Module) (A : Kˣ) (p : K[X]) :
    (reconstruction S basis A).scalar p=observe A p := by
  simp [reconstruction,SkeinReconstruction.Reconstruction.scalar]

end
end JonesRec.SkeinUV.CharacterReconstruction
#print axioms JonesRec.SkeinUV.CharacterReconstruction.observe_injective
#print axioms JonesRec.SkeinUV.CharacterReconstruction.reconstruction

namespace JonesRec.SkeinUV.CharacterReconstruction
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The unique polynomial represented by a native character value, whenever
it has a polynomial preimage. This definition does not inspect producer rows. -/
def recover (A : Kˣ) (value : RatFunc K) : K[X] := by
  classical
  exact if h : ∃ p, observe A p=value then h.choose else 0

@[simp] theorem recover_observe (A : Kˣ) (p : K[X]) : recover A (observe A p)=p := by
  classical
  unfold recover
  rw [dif_pos ⟨p,rfl⟩]
  exact observe_injective A (Exists.choose_spec (show ∃ q, observe A q=observe A p from ⟨p,rfl⟩))

@[simp] theorem recover_aeval (A : Kˣ) (p : K[X]) :
    recover A (aeval (character A) p)=p := recover_observe A p

/-- Recovery is justified by membership in the character image, rather than
by treating a scalar as a skein polynomial without reconstruction. -/
theorem observe_recover (A : Kˣ) (value : RatFunc K)
    (h : ∃ p, observe A p=value) : observe A (recover A value)=value := by
  classical
  unfold recover
  rw [dif_pos h]
  exact h.choose_spec

end
end JonesRec.SkeinUV.CharacterReconstruction
#print axioms JonesRec.SkeinUV.CharacterReconstruction.recover_observe
