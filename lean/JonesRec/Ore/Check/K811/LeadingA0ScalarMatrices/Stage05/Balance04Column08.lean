import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Balance04Column08
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 4 8 = Data.scalar 4 8 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Balance04Column08
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage05.Balance04Column08.balance
