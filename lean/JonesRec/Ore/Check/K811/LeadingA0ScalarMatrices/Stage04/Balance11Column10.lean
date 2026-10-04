import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance11Column10
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 11 10 = Data.scalar 11 10 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance11Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage04.Balance11Column10.balance
