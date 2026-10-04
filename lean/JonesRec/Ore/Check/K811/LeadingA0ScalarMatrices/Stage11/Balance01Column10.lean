import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance01Column10
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 1 10 = Data.scalar 1 10 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance01Column10
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance01Column10.balance
