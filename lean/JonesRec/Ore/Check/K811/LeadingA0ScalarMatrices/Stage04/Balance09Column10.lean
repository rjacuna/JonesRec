import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance09Column10
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 9 10 = Data.scalar 9 10 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance09Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance09Column10.balance
