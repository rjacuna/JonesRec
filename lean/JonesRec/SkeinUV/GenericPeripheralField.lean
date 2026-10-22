import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring

/-! Concrete generic coefficient field Q(t)(M) and the outward coefficient
shift. Both indeterminates and the shift are constructed, not assumed. -/
namespace JonesRec.SkeinUV.GenericPeripheralField
open Polynomial
open scoped nonZeroDivisors
noncomputable section
abbrev Coeff := RatFunc ℚ
abbrev Values := RatFunc Coeff

def baseT : Coeffˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
def t : Valuesˣ := Units.map (algebraMap Coeff Values) baseT
def m : Valuesˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
def scale : Coeffˣ := baseT^(-2:ℤ)

def polyScale : Coeff[X] ≃ₐ[Coeff] Coeff[X] :=
  Polynomial.algEquivOfCompEqX (C (scale:Coeff)*X) (C ((scale⁻¹:Coeffˣ):Coeff)*X)
    (by simp [Polynomial.mul_comp,←mul_assoc,←C_mul])
    (by simp [Polynomial.mul_comp,←mul_assoc,←C_mul])

private theorem scale_nonzero :
    Coeff[X]⁰ ≤ Coeff[X]⁰.comap polyScale.toAlgHom := by
  intro p hp
  exact map_mem_nonZeroDivisors polyScale.toAlgHom polyScale.injective hp

def sigmaAlg : Values →ₐ[Coeff] Values := RatFunc.mapAlgHom polyScale.toAlgHom scale_nonzero
def sigma : Values →+* Values := sigmaAlg.toRingHom

theorem sigma_t : sigma (t:Values)=(t:Values) := by
  exact sigmaAlg.commutes (baseT:Coeff)

private theorem sigma_polynomial (p : Coeff[X]) :
    sigma (algebraMap Coeff[X] Values p)=algebraMap Coeff[X] Values (polyScale p) := by
  change RatFunc.map polyScale.toAlgHom scale_nonzero (algebraMap Coeff[X] Values p)=_
  simpa using RatFunc.map_apply_div polyScale.toAlgHom scale_nonzero p 1

theorem sigma_m : sigma (m:Values)=(t:Values)^(-2:ℤ)*(m:Values) := by
  change sigma (RatFunc.X:Values)=_
  rw [←RatFunc.algebraMap_X,sigma_polynomial]
  simp [polyScale,Polynomial.algEquivOfCompEqX_apply,scale,t,baseT,m,map_zpow₀]

/-- A nonconstant monomial in M cannot equal any coefficient in Q(t). -/
theorem coefficient_sub_power_ne (c : Coeff) (k : ℕ) (hk : k≠0) :
    algebraMap Coeff Values c-(m:Values)^k≠0 := by
  intro h
  have hp : algebraMap Coeff[X] Values (C c-X^k)=0 := by
    simpa [m] using h
  have hz : C c-X^k=(0:Coeff[X]) := RatFunc.algebraMap_injective Coeff (by simpa using hp)
  have he := congrArg (fun p : Coeff[X] => p.coeff k) hz
  simp [Polynomial.coeff_C,hk,Ne.symm hk] at he

theorem gap_ne (a b : ℕ) (hb : b≠0) : (t:Values)^a-(m:Values)^b≠0 := by
  simpa [t] using coefficient_sub_power_ne ((baseT:Coeff)^a) b hb

theorem meridian_ne : (m:Values)-(m:Values)⁻¹≠0 := by
  intro h
  have he := congrArg (fun z : Values => z*(m:Values)) (sub_eq_zero.mp h)
  have he' : (m:Values)^2=1 := by simpa [pow_two,Units.ne_zero m] using he
  exact coefficient_sub_power_ne 1 2 (by decide) (by simpa [he'])

end
end JonesRec.SkeinUV.GenericPeripheralField
#print axioms JonesRec.SkeinUV.GenericPeripheralField.sigma_t
#print axioms JonesRec.SkeinUV.GenericPeripheralField.sigma_m
#print axioms JonesRec.SkeinUV.GenericPeripheralField.gap_ne
