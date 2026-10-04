import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance04Column00
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 4 0 = Data.scalar 4 0 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance04Column00
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance04Column00.balance
