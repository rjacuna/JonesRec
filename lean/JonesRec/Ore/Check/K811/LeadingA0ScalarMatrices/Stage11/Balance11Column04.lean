import JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Data
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column04
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv
open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow
theorem balance : Data.rawScalar 11 4 = Data.scalar 11 4 := by decide +kernel
end JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column04
#print axioms JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage11.Balance11Column04.balance
