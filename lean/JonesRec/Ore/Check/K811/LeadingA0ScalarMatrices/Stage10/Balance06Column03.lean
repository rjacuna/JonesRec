import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column03
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 6 3 = Data.scalar 6 3 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column03
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage10.Balance06Column03.balance
