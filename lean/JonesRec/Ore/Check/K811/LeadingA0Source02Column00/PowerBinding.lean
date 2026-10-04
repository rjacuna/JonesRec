import JonesRec.Ore.Check.K811.LeadingA0Source02Column00.Data
import JonesRec.Ore.Sys.SignedPolynomialPowers
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source02Column00.PowerBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
theorem power_list : ppowL Data.piInteger 1 = Data.powerInteger := by decide +kernel
theorem power_binding : signedNatPoly Quotient.ep Quotient.em = (polyOfList Data.piInteger) ^ 1 := by
  have h : ∀ i : Fin 2, (Quotient.ep.getD i.val 0 : ℤ) - (Quotient.em.getD i.val 0 : ℤ) = Data.powerInteger.getD i.val 0 := by decide +kernel
  apply signedNatPoly_eq_power_source _ _ _ _ _ power_list
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
theorem mapped_power : (signedNatPoly Quotient.ep Quotient.em).map (Int.castRingHom ℚ) = Data.P ^ 1 := by
  rw [power_binding, Polynomial.map_pow]
  rfl
end JonesRec.Ore.Check.K811.LeadingA0Source02Column00.PowerBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source02Column00.PowerBinding.power_list
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source02Column00.PowerBinding.power_binding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source02Column00.PowerBinding.mapped_power
