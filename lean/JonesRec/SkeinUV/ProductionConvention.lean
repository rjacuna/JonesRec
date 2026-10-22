import JonesRec.SkeinUV.Framing
import Mathlib.Algebra.Polynomial.Eval.SMul

/-! Exact order of run.compute_central and run.execute: diagram framing,
optional A inversion on coefficients, then the surface/slope correction. -/
namespace JonesRec.SkeinUV.ProductionConvention
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

def sigma (ι : K ≃+* K) (mirror : Bool) : K ≃+* K := if mirror then ι else RingEquiv.refl K

def reflected (ι : K ≃+* K) (mirror : Bool) (p : K[X]) : K[X] := p.map (sigma ι mirror).toRingHom

def signedFraming (mirror : Bool) (framing : ℤ) := if mirror then -framing else framing

def prepare (t : Kˣ) (ι : K ≃+* K) (mirror : Bool) (framing : ℤ) (p : K[X]) : K[X] :=
  reflected ι mirror (C (Framing.factor t framing)*p)

theorem sigma_factor (t : Kˣ) (ι : K ≃+* K) (hι : ι (t:K)=(t:K)⁻¹)
    (mirror : Bool) (w : ℤ) : sigma ι mirror (Framing.factor t w)=
      Framing.factor t (signedFraming mirror w) := by
  cases mirror with
  | false => rfl
  | true =>
    change ι (Framing.factor t w)=Framing.factor t (-w)
    rw [← Framing.mirror_factor]
    simp only [Framing.factor,map_zpow₀,map_neg,map_pow,hι,Units.val_inv_eq_inv_val]

theorem prepare_eq (t : Kˣ) (ι : K ≃+* K) (hι : ι (t:K)=(t:K)⁻¹)
    (mirror : Bool) (w : ℤ) (p : K[X]) : prepare t ι mirror w p=
      C (Framing.factor t (signedFraming mirror w))*reflected ι mirror p := by
  rw [prepare,reflected,Polynomial.map_mul,Polynomial.map_C]
  rw [show (sigma ι mirror).toRingHom (Framing.factor t w)=_ from sigma_factor t ι hι mirror w]
  rfl

def totalFraming (mirror : Bool) (diagramFraming surfaceWrithe slope : ℤ) :=
  signedFraming mirror diagramFraming-surfaceWrithe-slope

theorem combined_factor (t : Kˣ) (ι : K ≃+* K) (hι : ι (t:K)=(t:K)⁻¹)
    (mirror : Bool) (framing surfaceWrithe slope : ℤ) :
    Framing.factor t (-surfaceWrithe-slope) * sigma ι mirror (Framing.factor t framing)=
      Framing.factor t (totalFraming mirror framing surfaceWrithe slope) := by
  rw [sigma_factor t ι hι mirror framing,← Framing.factor_add]
  congr 1
  unfold totalFraming
  omega

end
end JonesRec.SkeinUV.ProductionConvention
#print axioms JonesRec.SkeinUV.ProductionConvention.prepare_eq
#print axioms JonesRec.SkeinUV.ProductionConvention.combined_factor
