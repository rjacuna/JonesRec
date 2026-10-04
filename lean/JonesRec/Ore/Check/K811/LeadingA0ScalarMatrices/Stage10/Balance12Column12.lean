import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column12
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 12 12 = Data.scalar 12 12 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column12
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance12Column12.balance
